import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas_then.bend as T
import ./lanes_boards.bend as Bo
import ./lanes_links.bend as Ln
import ../../Machine/proofs/owner_start_text.bend as Y
import ../../Machine/proofs/owner_start.bend as Os
import ../../Machine/proofs/ones.bend as On
import ./lanes_epoch.bend as Le
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn

# The first lane starts, said of the state
# ========================================
#
# Owner.start of ../../Machine/group.bend when no answer for pieces is due, up to what it wants of the memory (Y.Last). It reads the answer of the host (Answered of ./lanes_main.bend) and what the lanes said.

# no question is open any more, and the words 34 and 38 say how many pages the memory and the arrays have, as Host.puts of ./lanes_now.bend has it. While all go on, what the lanes said of their pages is kept
def Opened(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  Gc.And(S.Link.is(cs, two, G.At.asks(), 0), Gc.And(Hp.Ex(U32, q => Gc.And(S.Link.is(cs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})), Gc.And(N.Page.puts(bs, cs, 34, 1), Gc.And(N.Page.puts(bs, cs, 38, 2),
    Gc.Alt({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Gc.And(S.Link.is(cs, two, G.At.used(), t2), Gc.And(S.Link.is(cs, two, U32.inc(G.At.used()), u0), S.Link.is(cs, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh))))))))))

# the words that it may write are 4, 34 and 38 of the machine, and seven links
def Others(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  @+i: U32 -> @+j: U32 -> R.Miss(Y.Words(Y.Ask.none{}, 0, 0, 0, 0, 0, 0, 0, 0, 0), Ln.Areas(Ln.Halves(two)), 0, i, j) -> C.Kept(bs, cs, i, j)

# STATEMENT. m: the mode. t2, u0, fl, fh, w: what the board gave: the pages, those of full pieces, a bit for each free lane, and the lanes of the dispatch
def Law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+v: Mm.Buffers -> @+m: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs) -> S.View.of(bs, 0n, two, v) -> S.Link.is(bs, two, G.At.mode(), m) ->
    L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))) -> N.Asks.now(bs, two) -> Mn.Answered(two, bs) ->
      Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>} & Opened(two, bs, cs, m, t2, u0, fl, fh) & Others(two, bs, cs)>

# Proof
# -----

def Front() -> Sh.Code:
  T.Then(Os.Start(), Os.More())

def parts() -> {G.Owner.start() == T.Then(Front(), Y.Last()) : Sh.Code}:
  {==}

def front(+k: Y.Ask, +half: Nat, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +h: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked())))) -> {R.Go(Front(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Ln.Areas(half)) == Some{R.State{Nil{}, Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}} : Maybe<&2, R.State>}:
  +z = {R.State{Nil{}, Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)} : R.State}
  Os.seq(half, Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), m, t2, u0, fl, fh, w, Y.Asks(), G.Seq(Y.Hears(), Os.More()), R.State{Nil{}, Y.Asked(k, r4, al, tw, many, us, fu, fr, aw, sh)}, z, Os.asks(k, half, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w),
    Os.seq(half, Y.Asked(k, r4, al, tw, many, us, fu, fr, aw, sh), m, t2, u0, fl, fh, w, Y.Hears(), Os.More(), R.State{Nil{}, Os.Heard.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, z, Os.hears(k, half, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Os.more(k, half, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, h)))

# the number of the buffer
def ask.of(+x: U32, n: Nat, e: {Gr.U(n) == x : U32}, h: {Nat.is_lt(n, 3n) == True{} : Bool}) -> Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>:
  match n:
    case 0n:
      (Y.Ask.none{}, e)
    case 1n+(0n):
      (Y.Ask.memory{}, e)
    case 1n+(1n+(0n)):
      (Y.Ask.flat{}, e)
    case 1n+(1n+(1n+(+p))):
      K.lt.zero((Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>), p, h)

# what the host said of the buffer that was asked for
def Told(k: Y.Ask, +bs: Mm.Buffers) -> Data:
  match k:
    case Y.Ask.none{}:
      Unit
    case Y.Ask.memory{}:
      N.Pages.said(bs, 1)
    case Y.Ask.flat{}:
      N.Pages.said(bs, 2)

def told(k: Y.Ask, +bs: Mm.Buffers, h: Gc.Alt({Y.Ask.num(k) == 0 : U32}, N.Pages.said(bs, Y.Ask.num(k)))) -> Told(k, bs):
  match k h:
    case Y.Ask.none{} _:
      Unit{}
    case Y.Ask.memory{} Inl{e}:
      K.ft(N.Pages.said(bs, 1), Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 1, 0, e))
    case Y.Ask.memory{} Inr{p}:
      p
    case Y.Ask.flat{} Inl{e}:
      K.ft(N.Pages.said(bs, 2), Equal.cong(U32, Bool, x => U32.is_eq(x, 2), 2, 0, e))
    case Y.Ask.flat{} Inr{p}:
      p

# the buffer b and the word 4 are as before
def said.on(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +r4: U32, +h0: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h1: {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +e: {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}, h: N.Pages.said(bs, b)) -> N.Pages.said(cs, b):
  match h:
    case (+p, (+a, +c)):
      (p, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 4), Me.Read(bs, 0, 4), Some{p}, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 4), Some{r4}, Me.Read(bs, 0, 4), h1, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 4), Some{r4}, h0)), a), Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(bs, b), Some{U32.mul(p, 16384)}, e, c)))

# the word i has the value x, which is the old one or the answer
def page(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +old: U32, +r4: U32, +x: U32, +ho: {Me.Read(bs, 0, i) == Some{old} : Maybe<&2, U32>}, +hx: {Me.Read(cs, 0, i) == Some{x} : Maybe<&2, U32>}, +h4: {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, h: Gc.Alt({x == old : U32}, Gc.And({x == r4 : U32}, N.Pages.said(cs, b)))) -> N.Page.puts(bs, cs, i, b):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Some{x}, Me.Read(bs, 0, i), hx, (%Equal.sym(U32, x, old, e) : {Some{_} == Me.Read(bs, 0, i) : Maybe<&2, U32>}; Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, i), Some{old}, ho)))}
    case Inr{(e, +p)}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Some{x}, Me.Read(cs, 0, 4), hx, (%Equal.sym(U32, x, r4, e) : {Some{_} == Me.Read(cs, 0, 4) : Maybe<&2, U32>}; Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, 4), Some{r4}, h4))), p)}

# the memory: q: the lane had asked for more, l: and got it
def All.now(q: Bool, l: Bool, +k: Y.Ask, +r4: U32, +al: U32) -> U32:
  match q l:
    case True{} True{}:
      Y.All(k, r4, r4)
    case True{} False{}:
      Y.All(k, r4, al)
    case False{} _:
      Y.All(k, r4, al)

def alls.k(k: Y.Ask, +cs: Mm.Buffers, +r4: U32, +al: U32, h: Told(k, cs)) -> Gc.Alt({Y.All(k, r4, al) == al : U32}, Gc.And({Y.All(k, r4, al) == r4 : U32}, N.Pages.said(cs, 1))):
  match k:
    case Y.Ask.none{}:
      Inl{{==}}
    case Y.Ask.memory{}:
      Inr{({==}, h)}
    case Y.Ask.flat{}:
      Inl{{==}}

def twos.k(k: Y.Ask, +cs: Mm.Buffers, +r4: U32, +tw: U32, h: Told(k, cs)) -> Gc.Alt({Y.Two(k, r4, tw) == tw : U32}, Gc.And({Y.Two(k, r4, tw) == r4 : U32}, N.Pages.said(cs, 2))):
  match k:
    case Y.Ask.none{}:
      Inl{{==}}
    case Y.Ask.memory{}:
      Inl{{==}}
    case Y.Ask.flat{}:
      Inr{({==}, h)}

def got(k: Y.Ask, +r4: U32) -> {Y.All(k, r4, r4) == r4 : U32}:
  match k:
    case Y.Ask.none{}:
      {==}
    case Y.Ask.memory{}:
      {==}
    case Y.Ask.flat{}:
      {==}

def alls(q: Bool, l: Bool, +k: Y.Ask, +cs: Mm.Buffers, +r4: U32, +al: U32, +h: Told(k, cs), hq: Gc.Alt({q == False{} : Bool}, N.Pages.said(cs, 1))) -> Gc.Alt({All.now(q, l, k, r4, al) == al : U32}, Gc.And({All.now(q, l, k, r4, al) == r4 : U32}, N.Pages.said(cs, 1))):
  match q l hq:
    case True{} True{} Inl{e}:
      K.ft((Gc.Alt({Y.All(k, r4, r4) == al : U32}, Gc.And({Y.All(k, r4, r4) == r4 : U32}, N.Pages.said(cs, 1)))), e)
    case True{} True{} Inr{p}:
      Inr{(got(k, r4), p)}
    case True{} False{} _:
      alls.k(k, cs, r4, al, h)
    case False{} True{} _:
      alls.k(k, cs, r4, al, h)
    case False{} False{} _:
      alls.k(k, cs, r4, al, h)

# whether it waits for more memory
def Short.now(q: Bool, l: Bool, +sh: U32) -> U32:
  match q l:
    case True{} True{}:
      0
    case True{} False{}:
      3
    case False{} _:
      sh

def short(q: Bool, l: Bool, +sh: U32, e: {U32.is_eq(sh, 2) == q : Bool}) -> {U32.is_eq(Short.now(q, l, sh), 2) == False{} : Bool}:
  match q l:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      e
    case False{} False{}:
      e

def at.asks(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.asks()) == Some{Ar.Num{0}} : Maybe<&2, Ar.Val>}:
  match q l b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def at.short(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.short()) == Some{Ar.Num{Short.now(q, l, sh)}} : Maybe<&2, Ar.Val>}:
  match q l b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def at.all(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 34) == Some{Ar.Num{All.now(q, l, k, r4, al)}} : Maybe<&2, Ar.Val>}:
  match q l b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def at.two(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 38) == Some{Ar.Num{Y.Two(k, r4, tw)}} : Maybe<&2, Ar.Val>}:
  match q l b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def at.four(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 4) == Some{Ar.Num{r4}} : Maybe<&2, Ar.Val>}:
  match q l b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def at.used(q: Bool, l: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.used()) == Some{Ar.Num{t2}} : Maybe<&2, Ar.Val>}:
  match q l:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def at.full(q: Bool, l: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, U32.inc(G.At.used())) == Some{Ar.Num{u0}} : Maybe<&2, Ar.Val>}:
  match q l:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def at.free(q: Bool, l: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> {V.Find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.free()) == Some{Ar.Num{U32.add(Me.Ones(fl), Me.Ones(fh))}} : Maybe<&2, Ar.Val>}:
  match q l:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def manys(b: Bool, +q: Bool, +l: Bool, +two: Nat, +cs: Mm.Buffers, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +al1: V.All(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two)), 0, cs)) -> Gc.Alt({b == False{} : Bool}, Gc.And(S.Link.is(cs, two, G.At.used(), t2), Gc.And(S.Link.is(cs, two, U32.inc(G.At.used()), u0), S.Link.is(cs, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh)))))):
  match b:
    case False{}:
      Inl{{==}}
    case True{}:
      Inr{(Le.root.back(cs, two, Ln.Halves(two), G.At.used(), t2, Ln.halves(two), V.find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.used(), Ar.Num{t2}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.used(q, l, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), (Le.root.back(cs, two, Ln.Halves(two), U32.inc(G.At.used()), u0, Ln.halves(two), V.find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, U32.inc(G.At.used()), Ar.Num{u0}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.full(q, l, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), Le.root.back(cs, two, Ln.Halves(two), G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh)), Ln.halves(two), V.find(Y.Known(q, l, True{}, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.free(), Ar.Num{U32.add(Me.Ones(fl), Me.Ones(fh))}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.free(q, l, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)))))}

def opened(+q: Bool, +l: Bool, +b: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +hq: {U32.is_eq(sh, 2) == q : Bool}, +hb: {U32.is_eq(m, G.Mode.many()) == b : Bool}, +h4: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h34: {Me.Read(bs, 0, 34) == Some{al} : Maybe<&2, U32>}, +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +tk: Told(k, cs), +tq: Gc.Alt({q == False{} : Bool}, N.Pages.said(cs, 1)), +al1: V.All(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two)), 0, cs)) -> Opened(two, bs, cs, m, t2, u0, fl, fh):
  +c4 = K.p2.fst({Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 4) == True{} : Bool}, V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 4, Ar.Num{r4}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.four(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)))
  (Le.root.back(cs, two, Ln.Halves(two), G.At.asks(), 0, Ln.halves(two), V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.asks(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.asks(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), ((Short.now(q, l, sh), (Le.root.back(cs, two, Ln.Halves(two), G.At.short(), Short.now(q, l, sh), Ln.halves(two), V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 1n, G.At.short(), Ar.Num{Short.now(q, l, sh)}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.short(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), short(q, l, sh, hq))),
    (page(bs, cs, 34, 1, al, r4, All.now(q, l, k, r4, al), h34, K.p2.fst({Me.Read(cs, 0, 34) == Some{All.now(q, l, k, r4, al)} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 34) == True{} : Bool}, V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 34, Ar.Num{All.now(q, l, k, r4, al)}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.all(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), c4, alls(q, l, k, cs, r4, al, tk, tq)),
      (page(bs, cs, 38, 2, tw, r4, Y.Two(k, r4, tw), h38, K.p2.fst({Me.Read(cs, 0, 38) == Some{Y.Two(k, r4, tw)} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 38) == True{} : Bool}, V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 38, Ar.Num{Y.Two(k, r4, tw)}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.two(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w))), c4, twos.k(k, cs, r4, tw, tk)),
        (%Equal.sym(Bool, U32.is_eq(m, G.Mode.many()), b, hb) : Gc.Alt({_ == False{} : Bool}, Gc.And(S.Link.is(cs, two, G.At.used(), t2), Gc.And(S.Link.is(cs, two, U32.inc(G.At.used()), u0), S.Link.is(cs, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh)))))); manys(b, q, l, two, cs, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, al1))))))

def told.on(k: Y.Ask, +bs: Mm.Buffers, +cs: Mm.Buffers, +r4: U32, +h0: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h1: {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +e1: {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, +e2: {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, h: Told(k, bs)) -> Told(k, cs):
  match k:
    case Y.Ask.none{}:
      Unit{}
    case Y.Ask.memory{}:
      said.on(bs, cs, 1, r4, h0, h1, e1, h)
    case Y.Ask.flat{}:
      said.on(bs, cs, 2, r4, h0, h1, e2, h)

def due.on(+q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +r4: U32, +h0: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h1: {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +e1: {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, h: Gc.Alt({q == False{} : Bool}, N.Pages.said(bs, 1))) -> Gc.Alt({q == False{} : Bool}, N.Pages.said(cs, 1)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{p}:
      Inr{said.on(bs, cs, 1, r4, h0, h1, e1, p)}

def four(+q: Bool, +l: Bool, +b: Bool, +two: Nat, +cs: Mm.Buffers, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +al1: V.All(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two)), 0, cs)) -> {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 4) == True{} : Bool}, V.find(Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), 0n, 4, Ar.Num{r4}, Ln.Areas(Ln.Halves(two)), 0, cs, al1, at.four(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)))

def all.bs(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +h4: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h34: {Me.Read(bs, 0, 34) == Some{al} : Maybe<&2, U32>}, +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +gmany: S.Link.is(bs, two, G.At.many(), many), +gus: S.Link.is(bs, two, G.At.used(), us), +gfu: S.Link.is(bs, two, U32.inc(G.At.used()), fu), +gfr: S.Link.is(bs, two, G.At.free(), fr), +gaw: S.Link.is(bs, two, G.At.away.now(), aw), +gsh: S.Link.is(bs, two, G.At.short(), sh)) -> V.All(Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Ln.Areas(Ln.Halves(two)), 0, bs):
  ((h4, {==}), ((h34, {==}), ((h38, {==}), (Le.root(bs, two, Ln.Halves(two), G.At.asks(), Y.Ask.num(k), Ln.halves(two), {==}, ga), (Le.root(bs, two, Ln.Halves(two), G.At.many(), many, Ln.halves(two), {==}, gmany), (Le.root(bs, two, Ln.Halves(two), G.At.used(), us, Ln.halves(two), {==}, gus), (Le.root(bs, two, Ln.Halves(two), U32.inc(G.At.used()), fu, Ln.halves(two), {==}, gfu), (Le.root(bs, two, Ln.Halves(two), G.At.free(), fr, Ln.halves(two), {==}, gfr), (Le.root(bs, two, Ln.Halves(two), G.At.away.now(), aw, Ln.halves(two), {==}, gaw), (Le.root(bs, two, Ln.Halves(two), G.At.short(), sh, Ln.halves(two), {==}, gsh), Unit{}))))))))))

def sure(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +a: V.All(Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Ln.Areas(Ln.Halves(two)), 0, bs)) -> R.Sure(Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), bs, Ln.Areas(Ln.Halves(two)), 0):
  (ha, ({==}, (V.known(Y.Facts(m, t2, u0, fl, fh, w), vs, G.Base(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), ha, {==}), a)))

def law.at(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))), +h4: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h34: {Me.Read(bs, 0, 34) == Some{al} : Maybe<&2, U32>}, +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +gmany: S.Link.is(bs, two, G.At.many(), many), +gus: S.Link.is(bs, two, G.At.used(), us), +gfu: S.Link.is(bs, two, U32.inc(G.At.used()), fu), +gfr: S.Link.is(bs, two, G.At.free(), fr), +gaw: S.Link.is(bs, two, G.At.away.now(), aw), +gsh: S.Link.is(bs, two, G.At.short(), sh), +tk: Told(k, bs), +tq: Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), x: On.Whole(Front(), Y.Last(), n, Nil{}, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), bs, Ln.Areas(Ln.Halves(two)), 0)) -> Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>} & Opened(two, bs, cs, m, t2, u0, fl, fh) & Others(two, bs, cs)>:
  match x:
    case (+cs, (+run, (+goes, (_, (_, (_, +ac)))))):
      +su = sure(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, ha, all.bs(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, h4, h34, h38, ga, gmany, gus, gfu, gfr, gaw, gsh))
      +e1 = {K.p2.snd({Me.Read(cs, 1, 0) == Me.Read(bs, 1, 0) : Maybe<&2, U32>}, {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, On.stays(Front(), n, Nil{}, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), bs, Ln.Areas(Ln.Halves(two)), 0, cs, 1, 0, r, Ln.fine(two, sm), su, front(k, Ln.Halves(two), r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, hm), run, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))) : {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}}
      +e2 = {K.p2.snd({Me.Read(cs, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, On.stays(Front(), n, Nil{}, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), bs, Ln.Areas(Ln.Halves(two)), 0, cs, 2, 0, r, Ln.fine(two, sm), su, front(k, Ln.Halves(two), r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, hm), run, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))) : {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}}
      +c4 = {four(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, al), r4), U32.is_eq(m, G.Mode.many()), two, cs, U32.is_ge(many, w), k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, ac) : {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}}
      (cs, (goes, (opened(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, al), r4), U32.is_eq(m, G.Mode.many()), two, bs, cs, U32.is_ge(many, w), k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, {==}, {==}, h4, h34, h38, told.on(k, bs, cs, r4, h4, c4, e1, e2, tk), due.on(U32.is_eq(sh, 2), bs, cs, r4, h4, c4, e1, tq), ac), +i => +j => mi => On.stays(Front(), n, Nil{}, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), bs, Ln.Areas(Ln.Halves(two)), 0, cs, i, j, r, Ln.fine(two, sm), su, front(k, Ln.Halves(two), r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, hm), run, mi))))

def reg(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +h: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, sm: Sw.Small(two), vw: S.View.of(bs, 0n, two, v)) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}>:
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, _)}:
      %Gr.zero.l(Gr.U(p)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
      Sw.there.word(v, bs, bs, 0, Sl.Slice.size(two), p, f, g, h, w, s, {==})

def link(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +i: Nat, +hi: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v)) -> Sigma<&2, &2, U32, x => S.Link.is(bs, two, Gr.U(i), x)>:
  %Gr.nat(Sl.Slice.links(two), i) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
  reg(bs, two, v, Nat.add(Sl.Slice.links(two), i), K.le.lt(Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two), Sl.link.word(two, i, hi)), sm, vw)

def one(+bs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, +hx: S.Link.is(bs, two, i, x), hy: S.Link.is(bs, two, i, y)) -> {y == x : U32}:
  K.some.inj(U32, y, x, Equal.trans(Maybe<&2, U32>, Some{y}, S.Link(bs, two, i), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, i), Some{y}, hy), hx))

# what is said of the answer, of the values that the words have
def due(+bs: Mm.Buffers, +two: Nat, +sh: U32, +hs: S.Link.is(bs, two, G.At.short(), sh), h: Hp.Ex(U32, m => Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.short(), q), Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(q, 2) == False{} : Bool}), Gc.And(Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(q, 2) == False{} : Bool}), N.Pages.said(bs, 1)))))))) -> Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)):
  match h:
    case (_, (+q, (_, (+e, Inl{(_, +a)})))):
      Inl{(%one(bs, two, G.At.short(), sh, q, hs, e) : {U32.is_eq(_, 2) == False{} : Bool}; a)}
    case (_, (_, (_, (_, Inr{(_, p)})))):
      Inr{p}

def asked(+bs: Mm.Buffers, +two: Nat, +k: Y.Ask, +hk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), h: Hp.Ex(U32, i => Gc.And(S.Link.is(bs, two, G.At.asks(), i), Gc.Alt({i == 0 : U32}, N.Pages.said(bs, i))))) -> Told(k, bs):
  match h:
    case (+i, (+e, +a)):
      told(k, bs, (%one(bs, two, G.At.asks(), Y.Ask.num(k), i, hk, e) : Gc.Alt({_ == 0 : U32}, N.Pages.said(bs, _)); a))

def answered(+bs: Mm.Buffers, +two: Nat, +k: Y.Ask, +sh: U32, +hk: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +hs: S.Link.is(bs, two, G.At.short(), sh), h: Mn.Answered(two, bs)) -> K.P2(Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1))):
  match h:
    case (_, (a, b)):
      (asked(bs, two, k, hk, b), due(bs, two, sh, hs, a))

def law.values(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +k: Y.Ask, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))), +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +an: Mn.Answered(two, bs), xr4: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 4) == Some{x} : Maybe<&2, U32>}>, xal: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 34) == Some{x} : Maybe<&2, U32>}>, xtw: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 38) == Some{x} : Maybe<&2, U32>}>, xmany: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.many(), x)>, xus: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.used(), x)>, xfu: Sigma<&2, &2, U32, x => S.Link.is(bs, two, U32.inc(G.At.used()), x)>, xfr: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.free(), x)>, xaw: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.away.now(), x)>, xsh: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.short(), x)>) -> Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>} & Opened(two, bs, cs, m, t2, u0, fl, fh) & Others(two, bs, cs)>:
  match xr4 xal xtw xmany xus xfu xfr xaw xsh:
    case Tuple{+r4, +hr4} Tuple{+al, +hal} Tuple{+tw, +htw} Tuple{+many, +hmany} Tuple{+us, +hus} Tuple{+fu, +hfu} Tuple{+fr, +hfr} Tuple{+aw, +haw} Tuple{+sh, +hsh}:
      +a = answered(bs, two, k, sh, ga, hsh, an)
      law.at(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, sm, r, ha, hm, hr4, hal, htw, ga, hmany, hus, hfu, hfr, haw, hsh, K.p2.fst(Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), a), K.p2.snd(Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), a),
        On.whole(Front(), n, Nil{}, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), bs, Ln.Areas(Ln.Halves(two)), 0, Y.Last(), r, Ln.fine(two, sm), sure(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, ha, all.bs(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, hr4, hal, htw, ga, hmany, hus, hfu, hfr, haw, hsh)), {==}, front(k, Ln.Halves(two), r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, hm)))

def law.ask(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +v: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))), +vw: S.View.of(bs, 0n, two, v), +x: U32, +hx: S.Link.is(bs, two, G.At.asks(), x), +an: Mn.Answered(two, bs), s: Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>) -> Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>} & Opened(two, bs, cs, m, t2, u0, fl, fh) & Others(two, bs, cs)>:
  match s:
    case (+k, +e):
      law.values(vs, bs, two, n, m, t2, u0, fl, fh, w, k, sm, r, ha, hm, (%Equal.sym(U32, Y.Ask.num(k), x, e) : S.Link.is(bs, two, G.At.asks(), _); hx), an, reg(bs, two, v, 4n, {==}, sm, vw), reg(bs, two, v, 34n, {==}, sm, vw), reg(bs, two, v, 38n, {==}, sm, vw), link(bs, two, v, 55n, {==}, sm, vw), link(bs, two, v, 80n, {==}, sm, vw), link(bs, two, v, 81n, {==}, sm, vw), link(bs, two, v, 106n, {==}, sm, vw), link(bs, two, v, 84n, {==}, sm, vw), link(bs, two, v, 89n, {==}, sm, vw))

def law.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +v: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))), +vw: S.View.of(bs, 0n, two, v), ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs)) -> Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>} & Opened(two, bs, cs, m, t2, u0, fl, fh) & Others(two, bs, cs)>:
  match ak:
    case (+x, (+hx, +l)):
      law.ask(vs, bs, two, n, v, m, t2, u0, fl, fh, w, sm, r, ha, hm, vw, x, hx, an, ask.of(x, U32.to_nat(x), Ar.as.nat(x), No.lt.nat(x, 3, l)))

def opens() -> Law():
  +vs => +bs => +two => +n => +v => +m => +t2 => +u0 => +fl => +fh => +w => +sm => +r => +ha => +vw => +hx => +hm => ak => +an => law.of(vs, bs, two, n, v, m, t2, u0, fl, fh, w, sm, r, ha, hm, vw, ak, an)
