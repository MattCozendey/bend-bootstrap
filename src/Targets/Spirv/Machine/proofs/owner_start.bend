import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
import ./owner_start_text.bend as Y

# The start of the first lane is a computation, up to two questions with an unknown answer
# =========================================================================================

def Start() -> Sh.Code:
  G.Seq(Y.Asks(), G.Seq(Y.Hears(), Ma.End()))

def Tail() -> Sh.Code:
  G.Seq(Y.Shorts(), Y.Last())

def More() -> Sh.Code:
  G.Seq(Y.Answers(), G.Seq(Y.Shorts(), Ma.End()))

def parts() -> {G.Owner.start() == T.Then(Start(), G.Seq(Y.Answers(), Tail())) : Sh.Code}:
  {==}

def parts.more() -> {G.Seq(Y.Answers(), Tail()) == T.Then(More(), Y.Last()) : Sh.Code}:
  {==}

def asks(k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Y.Asks(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh)}} : Maybe<&2, R.State>}:
  match k:
    case Y.Ask.none{}:
      {==}
    case Y.Ask.memory{}:
      {==}
    case Y.Ask.flat{}:
      {==}

# nothing to do
def none(+links: Nat, +ps: V.Cells(), +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links)) == Some{R.State{Nil{}, ps}} : Maybe<&2, R.State>}:
  {==}

def Away() -> Sh.Code:
  G.Hold(G.K(G.At.away.now()), G.K(1), Ma.End())

def away.one(g: Bool, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Bool.pick(Sh.Code, g, Away(), Ma.End()), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, Bool.pick(U32, g, 1, aw), sh)}} : Maybe<&2, R.State>}:
  match g:
    case True{}:
      {==}
    case False{}:
      {==}

def away(+links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(G.When(Ma.Ge(G.M(G.K(G.At.many())), G.Width()), Away()), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, Bool.pick(U32, U32.is_ge(many, w), 1, aw), sh)}} : Maybe<&2, R.State>}:
  +g = U32.is_ge(many, w)
  +z = {R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, Bool.pick(U32, g, 1, aw), sh)} : R.State}
  T.go.if(g, Ma.Ge(G.M(G.K(G.At.many())), G.Width()), Away(), Ma.End(), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links), A.Num{Me.Bit(g)}, z, z, {==}, T.bit(g), away.one(g, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==})

# the words that the lanes said, then that question
def hears.yes(+links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(G.Hold(G.K(G.At.used()), G.V(G.T2()), G.Hold(G.K(U32.add(G.At.used(), 1)), G.V(G.U0()), G.Hold(G.K(G.At.free()), G.Bits.count(G.V(G.FL()), G.V(G.FH())), G.When(Ma.Ge(G.M(G.K(G.At.many())), G.Width()), Away())))), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, all, two, many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), Bool.pick(U32, U32.is_ge(many, w), 1, aw), sh)}} : Maybe<&2, R.State>}:
  away(links, r4, all, two, many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), aw, sh, m, t2, u0, fl, fh, w)

def Hears.code() -> Sh.Code:
  G.Hold(G.K(G.At.used()), G.V(G.T2()), G.Hold(G.K(U32.add(G.At.used(), 1)), G.V(G.U0()), G.Hold(G.K(G.At.free()), G.Bits.count(G.V(G.FL()), G.V(G.FH())), G.When(Ma.Ge(G.M(G.K(G.At.many())), G.Width()), Away()))))

def hears.one(b: Bool, k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Bool.pick(Sh.Code, b, Hears.code(), Ma.End()), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Heard(b, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  match b k:
    case True{} Y.Ask.none{}:
      hears.yes(links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)
    case True{} Y.Ask.memory{}:
      hears.yes(links, r4, r4, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)
    case True{} Y.Ask.flat{}:
      hears.yes(links, r4, all, r4, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)
    case False{} Y.Ask.none{}:
      {==}
    case False{} Y.Ask.memory{}:
      {==}
    case False{} Y.Ask.flat{}:
      {==}

def hears(+k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Y.Hears(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Heard(U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  +b = U32.is_eq(m, G.Mode.many())
  +z = {R.State{Nil{}, Y.Heard(b, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)} : R.State}
  T.go.if(b, Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), Hears.code(), Ma.End(), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links), A.Num{Me.Bit(b)}, z, z, {==}, T.bit(b), hears.one(b, k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==})

# one part after another
def seq(+links: Nat, +ps: V.Cells(), +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +c: Sh.Code, +d: Sh.Code, +z: R.State, +w1: R.State, hz: {R.Go(c, Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links)) == Some{z} : Maybe<&2, R.State>}, +hw: {R.Go(d, R.State.us(z), Y.Facts(m, t2, u0, fl, fh, w), R.State.ps(z), Y.Areas(links)) == Some{w1} : Maybe<&2, R.State>}) -> {R.Go(G.Seq(c, d), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links)) == Some{w1} : Maybe<&2, R.State>}:
  T.go.if(True{}, G.K(1), c, Ma.End(), d, Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links), A.Num{1}, z, w1, {==}, {==}, hz, hw)

def start(+k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Start(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Heard(U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  +z = {R.State{Nil{}, Y.Heard(U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)} : R.State}
  seq(links, Y.Words(k, r4, all, two, many, us, fu, fr, aw, sh), m, t2, u0, fl, fh, w, Y.Asks(), G.Seq(Y.Hears(), Ma.End()), R.State{Nil{}, Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh)}, z, asks(k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w),
    seq(links, Y.Asked(k, r4, all, two, many, us, fu, fr, aw, sh), m, t2, u0, fl, fh, w, Y.Hears(), Ma.End(), z, z, hears(k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==}))

# The copy that was too short
# ---------------------------

def Grown() -> Sh.Code:
  Ma.Put(0, G.K(G.Pages.all()), Sh.Exp.at{0, G.K(4)}, G.Hold(G.K(G.At.short()), G.K(0), Ma.End()))

def Ends() -> Sh.Code:
  G.Hold(G.K(G.At.short()), G.K(3), Ma.End())

def Test() -> Sh.Exp:
  Ma.Lt(G.Reg(G.Pages.all()), Sh.Exp.at{0, G.K(4)})

def grown.one(l: Bool, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Bool.pick(Sh.Code, l, Grown(), Ends()), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, Bool.pick(U32, l, r4, all), two, many, us, fu, fr, aw, Bool.pick(U32, l, 0, 3))}} : Maybe<&2, R.State>}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

def grown(+links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Sh.Code.if{Test(), Grown(), Ends(), Ma.End()}, Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, Bool.pick(U32, U32.is_lt(all, r4), r4, all), two, many, us, fu, fr, aw, Bool.pick(U32, U32.is_lt(all, r4), 0, 3))}} : Maybe<&2, R.State>}:
  +l = U32.is_lt(all, r4)
  +z = {R.State{Nil{}, Y.Words(Y.Ask.none{}, r4, Bool.pick(U32, l, r4, all), two, many, us, fu, fr, aw, Bool.pick(U32, l, 0, 3))} : R.State}
  T.go.if(l, Test(), Grown(), Ends(), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links), A.Num{Me.Bit(l)}, z, z, {==}, T.bit(l), grown.one(l, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==})

# what the words are, whatever was asked for and heard: one state of the same form
def Short(q: Bool, +l: Bool, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32) -> V.Cells():
  match q:
    case True{}:
      Y.Words(Y.Ask.none{}, r4, Bool.pick(U32, l, r4, all), two, many, us, fu, fr, aw, Bool.pick(U32, l, 0, 3))
    case False{}:
      Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh)

def shorts.one(q: Bool, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Bool.pick(Sh.Code, q, Sh.Code.if{Test(), Grown(), Ends(), Ma.End()}, Ma.End()), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Short(q, U32.is_lt(all, r4), r4, all, two, many, us, fu, fr, aw, sh)}} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      grown(links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)
    case False{}:
      {==}

def shorts(+links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Y.Shorts(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links)) == Some{R.State{Nil{}, Short(U32.is_eq(sh, 2), U32.is_lt(all, r4), r4, all, two, many, us, fu, fr, aw, sh)}} : Maybe<&2, R.State>}:
  +q = U32.is_eq(sh, 2)
  +z = {R.State{Nil{}, Short(q, U32.is_lt(all, r4), r4, all, two, many, us, fu, fr, aw, sh)} : R.State}
  T.go.if(q, Ma.Eq(G.M(G.K(G.At.short())), G.K(2)), Sh.Code.if{Test(), Grown(), Ends(), Ma.End()}, Ma.End(), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(Y.Ask.none{}, r4, all, two, many, us, fu, fr, aw, sh), Y.Areas(links), A.Num{Me.Bit(q)}, z, z, {==}, T.bit(q), shorts.one(q, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==})

def Said(q: Bool, +l: Bool, b: Bool, g: Bool, +k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> Data:
  {Y.Known(q, l, b, g, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w) == Bool.pick(V.Cells(), b, Short(q, l, r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), Bool.pick(U32, g, 1, aw), sh), Short(q, l, r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, us, fu, fr, aw, sh)) : V.Cells()}

def said(q: Bool, l: Bool, b: Bool, +g: Bool, k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> Said(q, l, b, g, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w):
  match q l b k:
    case True{} True{} True{} Y.Ask.none{}:
      {==}
    case True{} True{} True{} Y.Ask.memory{}:
      {==}
    case True{} True{} True{} Y.Ask.flat{}:
      {==}
    case True{} True{} False{} Y.Ask.none{}:
      {==}
    case True{} True{} False{} Y.Ask.memory{}:
      {==}
    case True{} True{} False{} Y.Ask.flat{}:
      {==}
    case True{} False{} True{} Y.Ask.none{}:
      {==}
    case True{} False{} True{} Y.Ask.memory{}:
      {==}
    case True{} False{} True{} Y.Ask.flat{}:
      {==}
    case True{} False{} False{} Y.Ask.none{}:
      {==}
    case True{} False{} False{} Y.Ask.memory{}:
      {==}
    case True{} False{} False{} Y.Ask.flat{}:
      {==}
    case False{} True{} True{} Y.Ask.none{}:
      {==}
    case False{} True{} True{} Y.Ask.memory{}:
      {==}
    case False{} True{} True{} Y.Ask.flat{}:
      {==}
    case False{} True{} False{} Y.Ask.none{}:
      {==}
    case False{} True{} False{} Y.Ask.memory{}:
      {==}
    case False{} True{} False{} Y.Ask.flat{}:
      {==}
    case False{} False{} True{} Y.Ask.none{}:
      {==}
    case False{} False{} True{} Y.Ask.memory{}:
      {==}
    case False{} False{} True{} Y.Ask.flat{}:
      {==}
    case False{} False{} False{} Y.Ask.none{}:
      {==}
    case False{} False{} False{} Y.Ask.memory{}:
      {==}
    case False{} False{} False{} Y.Ask.flat{}:
      {==}

def shorts.heard(b: Bool, +k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {R.Go(Y.Shorts(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Heard(b, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Y.Areas(links)) == Some{R.State{Nil{}, Y.Known(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), b, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  match b:
    case True{}:
      %Equal.sym(V.Cells(), Y.Known(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), True{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Short(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), Bool.pick(U32, U32.is_ge(many, w), 1, aw), sh), said(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), True{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)) :
        {R.Go(Y.Shorts(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Heard(True{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Y.Areas(links)) == Some{R.State{Nil{}, _}} : Maybe<&2, R.State>}
      shorts(links, r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), Bool.pick(U32, U32.is_ge(many, w), 1, aw), sh, m, t2, u0, fl, fh, w)
    case False{}:
      %Equal.sym(V.Cells(), Y.Known(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), False{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Short(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, us, fu, fr, aw, sh), said(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), False{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)) :
        {R.Go(Y.Shorts(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Heard(False{}, U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Y.Areas(links)) == Some{R.State{Nil{}, _}} : Maybe<&2, R.State>}
      shorts(links, r4, Y.All(k, r4, all), Y.Two(k, r4, two), many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)

def Heard.now(+k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Cells():
  Y.Heard(U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)

def Known.now(+k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Cells():
  Y.Known(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, all), r4), U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)

def not.of(q: Bool, h: L.Yes(Bool.not(q))) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

# no answer for the pieces is due
def answers(+links: Nat, +ps: V.Cells(), +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +h: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked())))) -> {R.Go(Y.Answers(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links)) == Some{R.State{Nil{}, ps}} : Maybe<&2, R.State>}:
  +q = U32.is_eq(m, G.Mode.asked())
  T.go.if(False{}, Ma.Eq(G.V(G.Mode()), G.K(G.Mode.asked())), G.Pieces.answer(), Ma.End(), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), ps, Y.Areas(links), A.Num{Me.Bit(q)}, R.State{Nil{}, ps}, R.State{Nil{}, ps}, {==}, Equal.trans(Bool, U32.is_ne(Me.Bit(q), 0), q, False{}, T.bit(q), not.of(q, h)), {==}, {==})

def more(+k: Y.Ask, +links: Nat, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +h: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked())))) -> {R.Go(More(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Heard.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Y.Areas(links)) == Some{R.State{Nil{}, Known.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  +ps = Heard.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)
  +z = {R.State{Nil{}, Known.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)} : R.State}
  seq(links, ps, m, t2, u0, fl, fh, w, Y.Answers(), G.Seq(Y.Shorts(), Ma.End()), R.State{Nil{}, ps}, z, answers(links, ps, m, t2, u0, fl, fh, w, h),
    seq(links, ps, m, t2, u0, fl, fh, w, Y.Shorts(), Ma.End(), z, z, shorts.heard(U32.is_eq(m, G.Mode.many()), k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), {==}))

def begins.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +i: U32, +j: U32, p: Y.Premises(vs, bs, links, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j)) -> T.Until(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), G.Seq(Y.Answers(), Tail()), R.State{Nil{}, Heard.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Y.Facts(m, t2, u0, fl, fh, w), bs, Y.Areas(links), 0, i, j):
  match p:
    case (+fi, (+r, (+ha, (+al, +mi)))):
      T.on(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), Start(), G.Seq(Y.Answers(), Tail()), R.State{Nil{}, Y.Words(k, r4, all, two, many, us, fu, fr, aw, sh)}, R.State{Nil{}, Heard.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Y.Facts(m, t2, u0, fl, fh, w), bs, Y.Areas(links), 0, i, j, r, fi, {==}, start(k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w),
        (bs, ((%parts() : {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(_, n, vs, bs) : Maybe<&2, Me.St>}; {==}), ((ha, ({==}, (V.known(Y.Facts(m, t2, u0, fl, fh, w), vs, G.Base(), A.Num{0}, Y.Areas(links), ha, {==}), al))), (mi, ({==}, {==}))))))

def begins() -> Y.Begins():
  +vs => +bs => +links => +n => +k => +r4 => +all => +two => +many => +us => +fu => +fr => +aw => +sh => +m => +t2 => +u0 => +fl => +fh => +w => +i => +j => p => begins.of(vs, bs, links, n, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j, p)

def starts.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +n: U32, +k: Y.Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +i: U32, +j: U32, +h: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))), p: Y.Premises(vs, bs, links, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j)) -> T.Until(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), Y.Last(), R.State{Nil{}, Known.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Y.Facts(m, t2, u0, fl, fh, w), bs, Y.Areas(links), 0, i, j):
  match p:
    case (+fi, (+r, +more1)):
      T.on(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), More(), Y.Last(), R.State{Nil{}, Heard.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, R.State{Nil{}, Known.now(k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Y.Facts(m, t2, u0, fl, fh, w), bs, Y.Areas(links), 0, i, j, r, fi, {==}, more(k, links, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, h), begins.of(vs, bs, links, n, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j, (fi, (r, more1))))

def starts() -> Y.Starts():
  +vs => +bs => +links => +n => +k => +r4 => +all => +two => +many => +us => +fu => +fr => +aw => +sh => +m => +t2 => +u0 => +fl => +fh => +w => +i => +j => +h => p => starts.of(vs, bs, links, n, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j, h, p)
