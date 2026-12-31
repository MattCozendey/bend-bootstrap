import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/prog_ok.bend as Pk
import ../../Link/proofs/ops_prim.bend as Op
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/turn.bend as Tu
import ../group.bend as Bg
import ./lanes_boot.bend as Lo

# The program that the compiler for lanes links
# =============================================
#
# Program.code of ../group.bend puts the table of the collector, the start and the turn before the functions of the program. Each is at its place in the memory of the machine, so the program starts as ./lanes_boot.bend says.

def Bodies() -> Data:
  List<&2, Cd.Body>

def Top(+bs: Bodies()) -> Nat:
  Lk.Bodies.top(bs, 8n)

def Pages(+top: Nat) -> U32:
  Lk.Frames.pages(U32.from_nat(top))

def Boot(+top: Nat, +forks: Bool) -> Cd.Body:
  Cd.Out.body(Bg.Boot.out(Pages(top), Bg.Slices.pages(U32.from_nat(top)), forks), Lk.Fn.boot(), 0n)

def Turn() -> Cd.Body:
  Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)

# all functions of the program, whose own are bs
def All(+bs: Bodies(), +forks: Bool) -> Bodies():
  Con{Bg.Collects.body(), Con{Boot(Top(bs), forks), Con{Turn(), bs}}}

def Places(+bs: Bodies(), +forks: Bool) -> Pl.Places:
  Lk.Bodies.places(All(bs, forks))

def Labels(+bs: Bodies(), +forks: Bool) -> Lb.Labels:
  Lk.Labels.of(All(bs, forks), Lb.Labels.none())

def Linked(+bs: Bodies(), +forks: Bool) -> List<&2, U32>:
  Lk.Bodies.link(All(bs, forks), Places(bs, forks), Labels(bs, forks))

def Two(+bs: Bodies()) -> U32:
  U32.mul(2, U32.from_nat(Top(bs)))

def code.is.at(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>, +ws: List<&2, U32>, +e: {Bg.Code.skip(Bg.Code.head(ws)) == code : List<&2, U32>}, h: Pk.BodiesCodeOk(All(bs, forks), U32.from_nat(Top(bs)), ws)) ->
  K.P2({code == Lo.Code(Two(bs), Linked(bs, forks)) : List<&2, U32>}, K.P2(Nu.DistinctKeys(All(bs, forks)), {Lk.Labels.fit(Labels(bs, forks)) == True{} : Bool})):
  (f, (d, +w)) = h
  (Equal.trans(List<&2, U32>, code, Bg.Code.skip(Bg.Code.head(ws)), Lo.Code(Two(bs), Linked(bs, forks)), Equal.sym(List<&2, U32>, Bg.Code.skip(Bg.Code.head(ws)), code, e),
    Equal.cong(List<&2, U32>, List<&2, U32>, x => Bg.Code.skip(Bg.Code.head(x)), ws, Bt.EntryCode(Two(bs), Linked(bs, forks)), w)), (d, f))

def code.is.of(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>, h: Sigma<&2, &2, List<&2, U32>, ws => K.P2({Lk.Bodies.code(All(bs, forks), U32.from_nat(Top(bs))) == Some{ws} : Maybe<&2, List<&2, U32>>}, {Bg.Code.skip(Bg.Code.head(ws)) == code : List<&2, U32>})>) ->
  K.P2({code == Lo.Code(Two(bs), Linked(bs, forks)) : List<&2, U32>}, K.P2(Nu.DistinctKeys(All(bs, forks)), {Lk.Labels.fit(Labels(bs, forks)) == True{} : Bool})):
  (+ws, (e, +f)) = h
  code.is.at(bs, forks, code, ws, f, Pk.bodies.code.ok(All(bs, forks), U32.from_nat(Top(bs)), ws, e))

# what Program.code asks of a program, and what it gives
def Fits(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>) -> Data:
  K.P2(K.P2({N.fits(Nms.n24(), Top(bs)) == True{} : Bool}, Dp.CodeFits(code)),
    K.P2({code == Lo.Code(Two(bs), Linked(bs, forks)) : List<&2, U32>}, K.P2(Nu.DistinctKeys(All(bs, forks)), {Lk.Labels.fit(Labels(bs, forks)) == True{} : Bool})))

def code.in(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>, +ws: List<&2, U32>, +lim: U32, +el: {lim == 1073725440 : U32}, +t24: {N.fits(Nms.n24(), Top(bs)) == True{} : Bool},
  +e: {Lk.Bodies.code(All(bs, forks), U32.from_nat(Top(bs))) == Some{ws} : Maybe<&2, List<&2, U32>>},
  h: K.P2({Nat.is_le(List.length(&2, U32, Bg.Code.skip(Bg.Code.head(ws))), U32.to_nat(lim)) == True{} : Bool}, {code == Bg.Code.skip(Bg.Code.head(ws)) : List<&2, U32>})) -> Fits(bs, forks, code):
  (le, +x) = h
  +y = Bg.Code.skip(Bg.Code.head(ws))
  ((t24, (lim, (el, (%Equal.sym(List<&2, U32>, code, y, x) : {Nat.is_le(List.length(&2, U32, _), U32.to_nat(lim)) == True{} : Bool}; le)))), code.is.of(bs, forks, code, (ws, (e, Equal.sym(List<&2, U32>, code, y, x)))))

def code.bind(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>, +lim: U32, +el: {lim == 1073725440 : U32}, +t24: {N.fits(Nms.n24(), Top(bs)) == True{} : Bool},
  h: Sigma<&2, &2, List<&2, U32>, ws => K.P2({Lk.Bodies.code(All(bs, forks), U32.from_nat(Top(bs))) == Some{ws} : Maybe<&2, List<&2, U32>>}, {Lk.Code.fit.in(Bg.Code.skip(Bg.Code.head(ws)), lim) == Some{code} : Maybe<&2, List<&2, U32>>})>) -> Fits(bs, forks, code):
  (+ws, (+e, f)) = h
  +y = Bg.Code.skip(Bg.Code.head(ws))
  code.in(bs, forks, code, ws, lim, el, t24, e, Pk.pick.some.none(List<&2, U32>, Nat.is_le(List.length(&2, U32, y), U32.to_nat(lim)), y, code, f))

# the most values that a function may have when the compiler allows lim (Program.code of ../group.bend)
def Cap(+lim: U32) -> U32:
  Bool.pick(U32, U32.is_lt(lim, 16777216), lim, 16777215)

# THE COMPILER MAKES THIS CODE of the bodies bs, with some limit for the values of a function: it has one limit for its first try and one for the second
def Coded(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, lim => {Bg.Program.code(bs, forks, Top(bs), lim) == Some{code} : Maybe<&2, List<&2, U32>>}>

def code.go(ok: Bool, +bs: Bodies(), +forks: Bool, +code: List<&2, U32>, +lim: U32, +top: {Nat.is_le(Top(bs), U32.to_nat(Cap(lim))) == ok : Bool}, e: {Bg.Program.code.go(ok, forks, bs, U32.from_nat(Top(bs))) == Some{code} : Maybe<&2, List<&2, U32>>}) -> Fits(bs, forks, code):
  match ok top e:
    case False{} _ x: K.none.some(List<&2, U32>, Fits(bs, forks, code), code, x)
    case True{} +t x:
      code.bind(bs, forks, code, Lk.Code.limit(), {==}, Pk.top.fits24(Top(bs), lim, t),
        Op.bind.some(List<&2, U32>, List<&2, U32>, Lk.Bodies.code(All(bs, forks), U32.from_nat(Top(bs))), ws => Lk.Code.fit.in(Bg.Code.skip(Bg.Code.head(ws)), Lk.Code.limit()), code, x))

# LEMMA: the frames and the code fit, the code is this, all functions have names of their own, and the labels have their room
def code.is(+bs: Bodies(), +forks: Bool, +code: List<&2, U32>, c: Coded(bs, forks, code)) -> Fits(bs, forks, code):
  (+lim, e) = c
  code.go(Nat.is_le(Top(bs), U32.to_nat(Cap(lim))), bs, forks, code, lim, {==}, e)

# LEMMA: each function is at its place
def len.out(o: Cd.Out, +f: Nt.Fn, +rest: Bodies(), h: Ly.BodiesLen(rest)) -> Ly.BodiesLen(Con{Cd.Out.body(o, f, 0n), rest}):
  match o:
    case Cd.Out{_, _, _}: ({==}, h)

def lens(+bs: Bodies(), +forks: Bool, h: Ly.BodiesLen(bs)) -> Ly.BodiesLen(All(bs, forks)):
  ({==}, len.out(Bg.Boot.out(Pages(Top(bs)), Bg.Slices.pages(U32.from_nat(Top(bs))), forks), Lk.Fn.boot(), Con{Turn(), bs}, len.out(Lk.Turn.out(), Lk.Fn.turn(), bs, h)))

# the start of the program, and all functions at their places from here
def At(+bs: Bodies(), +forks: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Ly.BodiesCode(All(bs, forks), Re.Nums{Places(bs, forks), Labels(bs, forks), Nil{}}, m, 5), Nu.PlacesAt(All(bs, forks), 5, Re.Nums{Places(bs, forks), Labels(bs, forks), Nil{}}))

def placed(+bs: Bodies(), +forks: Bool, +m: Mm.Buffers, len: Ly.BodiesLen(bs), d: Nu.DistinctKeys(All(bs, forks)), h: De.Code(Linked(bs, forks), m, 5)) -> At(bs, forks, m):
  (Ly.bodies.link.at(All(bs, forks), Places(bs, forks), Labels(bs, forks), Nil{}, m, 5, lens(bs, forks, len), h), Nu.places.of(All(bs, forks), Labels(bs, forks), Nil{}, d))

# The words of the start do not depend on the function that runs: no constant of it is a header
def boot.plain.of(b: Bool, forks: Bool, +n: U32, +all: U32, +nn: Re.Nums) ->
  {Re.Body.here(nn, Ly.Body.ws(Cd.Out.body(Ln.Line(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Lo.Cells(Lo.On(), n, all, forks)}}, Lo.Cells(Lo.On(), n, all, forks))), Lk.Fn.boot(), 0n))) ==
    Ly.Body.ws(Cd.Out.body(Ln.Line(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Lo.Cells(Lo.On(), n, all, forks)}}, Lo.Cells(Lo.On(), n, all, forks))), Lk.Fn.boot(), 0n)) : List<&2, Cd.Word32>}:
  match b forks:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def boot.plain(+forks: Bool, +n: U32, +all: U32, +nn: Re.Nums) -> {Re.Body.here(nn, Ly.Body.ws(Cd.Out.body(Bg.Boot.out(n, all, forks), Lk.Fn.boot(), 0n))) == Ly.Body.ws(Cd.Out.body(Bg.Boot.out(n, all, forks), Lk.Fn.boot(), 0n)) : List<&2, Cd.Word32>}:
  %Equal.sym(Cd.Out, Bg.Boot.out(n, all, forks), Ln.Line(Lo.Steps(Lo.On(), n, all, forks)), Lo.boot.is(n, all, forks)) : {Re.Body.here(nn, Ly.Body.ws(Cd.Out.body(_, Lk.Fn.boot(), 0n))) == Ly.Body.ws(Cd.Out.body(_, Lk.Fn.boot(), 0n)) : List<&2, Cd.Word32>}
  boot.plain.of(U32.is_lt(1, n), forks, n, all, nn)

# The program
# -----------

def Nums(+bs: Bodies(), +forks: Bool, +ms: Re.Marks()) -> Re.Nums:
  Re.Nums{Places(bs, forks), Labels(bs, forks), ms}

def Body.size(b: Cd.Body) -> U32:
  match b:
    case Cd.Body{_, _, n, _}: n

# where the turn is
def TurnAt(+bs: Bodies(), +forks: Bool) -> U32:
  U32.add(88, Body.size(Boot(Top(bs), forks)))

# the second word of the table of the collector: where the first collector is
def Place0(+bs: Bodies(), +forks: Bool) -> U32:
  Lk.Word32.number(Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(0n)}}, Places(bs, forks), Labels(bs, forks))

# the words after the first two of the table of the collector
def Tail(+bs: Bodies(), +forks: Bool) -> List<&2, U32>:
  Lk.Words.link(List.drop(&2, Cd.Word32, Ly.Body.ws(Bg.Collects.body()), 2n), Places(bs, forks), Labels(bs, forks), Lk.Bodies.link(Con{Boot(Top(bs), forks), Con{Turn(), bs}}, Places(bs, forks), Labels(bs, forks)))

def tail.is(+bs: Bodies(), +forks: Bool) -> {Linked(bs, forks) == Con{0, Con{Place0(bs, forks), Tail(bs, forks)}} : List<&2, U32>}:
  {==}

# the functions of the program and the turn are there, where their places say
def Rest(+bs: Bodies(), +forks: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Ly.BodiesCode(Con{Turn(), bs}, Nums(bs, forks, Nil{}), m, TurnAt(bs, forks)), Nu.PlacesAt(Con{Turn(), bs}, TurnAt(bs, forks), Nums(bs, forks, Nil{})))

def rest.of(b: Cd.Body, t: Cd.Body, +bs: Bodies(), +nn: Re.Nums, +m: Mm.Buffers, h: K.P2(Ly.BodiesCode(Con{Bg.Collects.body(), Con{b, Con{t, bs}}}, nn, m, 5), Nu.PlacesAt(Con{Bg.Collects.body(), Con{b, Con{t, bs}}}, 5, nn))) ->
  K.P2(De.Code(De.Link.words(Ly.Body.ws(b), nn, Nil{}), m, 88), K.P2(Ly.BodiesCode(Con{t, bs}, nn, m, U32.add(88, Body.size(b))), Nu.PlacesAt(Con{t, bs}, U32.add(88, Body.size(b)), nn))):
  match b t h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{Tuple{_, Tuple{x, r}}, Tuple{_, Tuple{_, p}}}: (x, (r, p))

def boot.at(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +m: Mm.Buffers, len: Ly.BodiesLen(bs), d: Nu.DistinctKeys(All(bs, forks)), h: De.Code(Con{0, Con{Place0(bs, forks), Tail(bs, forks)}}, m, 5)) ->
  De.Code(De.Link.words(Re.Body.here(Nums(bs, forks, ms), Ly.Body.ws(Boot(Top(bs), forks))), Nums(bs, forks, ms), Nil{}), m, 88):
  %Equal.sym(List<&2, Cd.Word32>, Re.Body.here(Nums(bs, forks, ms), Ly.Body.ws(Boot(Top(bs), forks))), Ly.Body.ws(Boot(Top(bs), forks)), boot.plain(forks, Pages(Top(bs)), Bg.Slices.pages(U32.from_nat(Top(bs))), Nums(bs, forks, ms))) : De.Code(De.Link.words(_, Nums(bs, forks, ms), Nil{}), m, 88)
  K.p2.fst(De.Code(De.Link.words(Ly.Body.ws(Boot(Top(bs), forks)), Nums(bs, forks, Nil{}), Nil{}), m, 88), Rest(bs, forks, m), rest.of(Boot(Top(bs), forks), Turn(), bs, Nums(bs, forks, Nil{}), m, placed(bs, forks, m, len, d, h)))

# what the steps of its start say of the grants
def Said(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +most: U32, +grows: Ln.Grants()) -> Ln.Res:
  Lo.Run0(forks, Nums(bs, forks, ms), Top(bs), Bg.Slices.pages(U32.from_nat(Top(bs))), most, grows)

# LAW: the program that the compiler for lanes links from the functions bs. It is out of memory in 91 steps, or it comes to its first turn as Started of ./lanes_boot.bend says.
# ms: any marks of forks. That the number of pages of the slices is not past 32 bits is not said here: from frames of 1048572 locals on it is
def Starts(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32) -> Data:
  K.P2(K.P2(Rest(bs, forks, Sv.Spirv.first(code)), Re.Place.at(Nums(bs, forks, ms), Lk.Fn.turn(), TurnAt(bs, forks))),
    Lo.Started(Said(bs, forks, ms, most, grows), Nums(bs, forks, ms), Top(bs), Two(bs), TurnAt(bs, forks), max, oks, Bg.Slices.pages(U32.from_nat(Top(bs))), Md.Start(code, rounds, grows, ins), Sv.Spirv.first(code), ins, Nil{}, most))

def turn.place(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), h: Nu.PlacesAt(Con{Turn(), bs}, TurnAt(bs, forks), Nums(bs, forks, Nil{}))) -> Re.Place.at(Nums(bs, forks, ms), Lk.Fn.turn(), TurnAt(bs, forks)):
  (p, _) = h
  p

def starts.at(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +t24: {N.fits(Nms.n24(), Top(bs)) == True{} : Bool}, +len: Ly.BodiesLen(bs), +d: Nu.DistinctKeys(All(bs, forks)), +lim: U32, +el: {lim == 1073725440 : U32}, +hlim: {Nat.is_le(List.length(&2, U32, Lo.Code(Two(bs), Linked(bs, forks))), U32.to_nat(lim)) == True{} : Bool},
  +r: Rest(bs, forks, Sv.Spirv.first(Lo.Code(Two(bs), Linked(bs, forks))))) -> Starts(bs, forks, ms, max, oks, Lo.Code(Two(bs), Linked(bs, forks)), rounds, grows, ins, most):
  +p = turn.place(bs, forks, ms, K.p2.snd(Ly.BodiesCode(Con{Turn(), bs}, Nums(bs, forks, Nil{}), Sv.Spirv.first(Lo.Code(Two(bs), Linked(bs, forks))), TurnAt(bs, forks)), Nu.PlacesAt(Con{Turn(), bs}, TurnAt(bs, forks), Nums(bs, forks, Nil{})), r))
  ((r, p), Lo.start(forks, Nums(bs, forks, ms), Top(bs), TurnAt(bs, forks), max, oks, Bg.Slices.pages(U32.from_nat(Top(bs))), 0, Place0(bs, forks), Tail(bs, forks), rounds, grows, ins, most, hm, p, hh, t24, lim,
    (%Equal.sym(U32, lim, 1073725440, el) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlim, +m => h => boot.at(bs, forks, ms, m, len, d, h)))

def code.rest(+bs: Bodies(), +forks: Bool, +m: Mm.Buffers, +len: Ly.BodiesLen(bs), +d: Nu.DistinctKeys(All(bs, forks)), h: De.Code(Lo.Code(Two(bs), Linked(bs, forks)), m, 0)) -> Rest(bs, forks, m):
  (_, (_, (_, (_, (_, l))))) = h
  K.p2.snd(De.Code(De.Link.words(Ly.Body.ws(Boot(Top(bs), forks)), Nums(bs, forks, Nil{}), Nil{}), m, 88), Rest(bs, forks, m), rest.of(Boot(Top(bs), forks), Turn(), bs, Nums(bs, forks, Nil{}), m, placed(bs, forks, m, len, d, l)))

def starts.fits(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +t24: {N.fits(Nms.n24(), Top(bs)) == True{} : Bool}, +len: Ly.BodiesLen(bs), +d: Nu.DistinctKeys(All(bs, forks)), +e: {code == Lo.Code(Two(bs), Linked(bs, forks)) : List<&2, U32>}, +fits: Dp.CodeFits(Lo.Code(Two(bs), Linked(bs, forks)))) -> Starts(bs, forks, ms, max, oks, code, rounds, grows, ins, most):
  (+lim, (+el, +hl)) = fits
  %Equal.sym(List<&2, U32>, code, Lo.Code(Two(bs), Linked(bs, forks)), e) : Starts(bs, forks, ms, max, oks, _, rounds, grows, ins, most)
  starts.at(bs, forks, ms, max, oks, rounds, grows, ins, most, hh, hm, t24, len, d, lim, el, hl,
    code.rest(bs, forks, Sv.Spirv.first(Lo.Code(Two(bs), Linked(bs, forks))), len, d, Dp.first.code(Lo.Code(Two(bs), Linked(bs, forks)), (lim, (el, hl)))))

def starts.of(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +t24: {N.fits(Nms.n24(), Top(bs)) == True{} : Bool}, +len: Ly.BodiesLen(bs), +fits: Dp.CodeFits(code), h: K.P2({code == Lo.Code(Two(bs), Linked(bs, forks)) : List<&2, U32>}, K.P2(Nu.DistinctKeys(All(bs, forks)), {Lk.Labels.fit(Labels(bs, forks)) == True{} : Bool}))) ->
  Starts(bs, forks, ms, max, oks, code, rounds, grows, ins, most):
  (+e, (+d, _)) = h
  starts.fits(bs, forks, ms, max, oks, code, rounds, grows, ins, most, hh, hm, t24, len, d, e, (%e : Dp.CodeFits(_); fits))

def starts.in(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +len: Ly.BodiesLen(bs), h: Fits(bs, forks, code)) -> Starts(bs, forks, ms, max, oks, code, rounds, grows, ins, most):
  ((+t24, +fits), x) = h
  starts.of(bs, forks, ms, max, oks, code, rounds, grows, ins, most, hh, hm, t24, len, fits, x)

def starts(+bs: Bodies(), +forks: Bool, +ms: Re.Marks(), +max: Nat, +oks: List<&2, Bool>, +code: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hh: {Re.Marks.has_host(ms) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +len: Ly.BodiesLen(bs), +e: Coded(bs, forks, code)) -> Starts(bs, forks, ms, max, oks, code, rounds, grows, ins, most):
  starts.in(bs, forks, ms, max, oks, code, rounds, grows, ins, most, hh, hm, len, code.is(bs, forks, code, e))
