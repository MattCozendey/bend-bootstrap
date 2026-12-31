# Link: a program that an edit has moved runs as the fresh one
# ==============================================================
#
# relocation.bend says when a program is the fresh one with its functions in another order and with room between them. Such a
# program has each function at its place too (moved.bend), and boot first. That is all that session.bend asks of a program.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Build/impl.bend as C
import ../../Build/proofs/status.bend as St
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../impl.bend as Lk
import ../relocation.bend as Rl
import ../spec.bend as Ls
import ./block.bend as Bl
import ./boot.bend as Bt
import ./decode.bend as De
import ./decode_prog.bend as Dp
import ./layout.bend as Ly
import ./moved.bend as Mv
import ./nums.bend as Ln
import ./prog_ok.bend as Pk
import ./rel.bend as Re
import ./session.bend as Ss

def Bodies() -> Data: List<&2, Cd.Body>
def Bytes() -> Data: List<&2, Word(8n)>

def Turn() -> Cd.Body:
  Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)

def Labels(+top: U32, +tail: Bodies()) -> Lb.Labels:
  Lk.Labels.of(Con{Rl.Boot(top), tail}, Lb.Labels.none())

# Rl.Moved as data, so that a proof can look at it more than once
def Placed(+top: U32, +tail: Bodies(), +w: Bytes()) -> Data:
  Sigma<&2, &2, Bodies(), ordered => Sigma<&2, &2, Rl.Order<tail, ordered>, _ => Sigma<&2, &2, List<&2, Nat>, gaps => Sigma<&2, &2, Bodies(), placed =>
    K.P2({placed == Rl.Bodies.pad(Con{Rl.Boot(top), ordered}, gaps) : Bodies()}, Sigma<&2, &2, List<&2, U32>, code =>
      K.P2({Lk.Bodies.code.if(True{}, placed, Lk.Bodies.places(placed), Labels(top, tail), top) == Some{code} : Maybe<&2, List<&2, U32>>},
        K.P2({Lk.Code.fit.in(code, Lk.Box.limit(Lk.Box{})) == Some{code} : Maybe<&2, List<&2, U32>>}, {w == C.Code.bytes.box(Lk.Box{}, code) : Bytes()}))>)>>>>

def placed.of(+top: U32, +tail: Bodies(), +w: Bytes(), m: Rl.Moved(top, tail, w)) -> Placed(top, tail, w):
  (ordered, (order, (gaps, (placed, (ep, (code, (ec, (ef, ew)))))))) = m
  (ordered, (order, (gaps, (placed, (ep, (code, (ec, (ef, ew))))))))

# the bytes w are the fresh program of c, or that program moved
def Coded(+c: Rp.Source, +w: Bytes()) -> Data:
  Sigma<&2, &2, U32, most => Either<&2, &2, {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, Bytes()>},
    Sigma<&2, &2, Bytes(), v => K.P2({Ls.Source.bytes(c, most) == Some{v} : Maybe<&2, Bytes()>}, Placed(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)), Con{Turn(), Ls.Source.bodies(c)}, w))>>>

def fresh(-c: Rp.Source, +most: U32, -w: Bytes(), made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, Bytes()>}) -> Coded(c, w):
  (most, Inl{made})

# The code of a moved program
# ---------------------------

def fit.le(b: Bool, +code: List<&2, U32>, e: {Bool.pick(Maybe<&2, List<&2, U32>>, b, Some{code}, None{}) == Some{code} : Maybe<&2, List<&2, U32>>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(List<&2, U32>, {False{} == True{} : Bool}, code, e)

def code.fits(+code: List<&2, U32>, e: {Lk.Code.fit.in(code, Lk.Box.limit(Lk.Box{})) == Some{code} : Maybe<&2, List<&2, U32>>}) -> Dp.CodeFits(code):
  (1073725440, ({==}, fit.le(Nat.is_le(List.length(&2, U32, code), U32.to_nat(1073725440)), code, e)))

# a function with more words after its own
def pad.boots(b: Cd.Body, +gap: Nat, +rest: Bodies(), +ps: Pl.Places, +ls: Lb.Labels) -> Ss.Boots(b, ps, ls, Lk.Bodies.link(Con{Rl.Body.pad(b, gap), rest}, ps, ls)):
  match b:
    case Cd.Body{_, _, _, +ws}:
      +zeros = List.replicate(Cd.Word32, gap, Cd.Word32.k{0})
      +n = {Re.Nums{ps, ls} : Re.Nums}
      (De.Link.words(zeros, n, Lk.Bodies.link(rest, ps, ls)), Bl.link.append(ws, zeros, n, Lk.Bodies.link(rest, ps, ls)))

def boots.pad(+b: Cd.Body, +ordered: Bodies(), gaps: List<&2, Nat>, +ps: Pl.Places, +ls: Lb.Labels) -> Ss.Boots(b, ps, ls, Lk.Bodies.link(Rl.Bodies.pad(Con{b, ordered}, gaps), ps, ls)):
  match gaps:
    case Nil{}:
      Ss.boots.link(b, ordered, ps, ls, Lk.Bodies.link(Con{b, ordered}, ps, ls), {==})
    case Con{+g, +ns}:
      pad.boots(b, g, Rl.Bodies.pad(ordered, ns), ps, ls)

# each function of the program is at its place
def inside(+b: Cd.Body, +tail: Bodies(), +ordered: Bodies(), +gaps: List<&2, Nat>, +ls: Lb.Labels, +m: Mm.Buffers, +order: Rl.Order<tail, ordered>,
  hlen: Ly.BodiesLen(Con{b, tail}), hdist: Ln.DistinctKeys(Con{b, tail}),
  hc: De.Code(Lk.Bodies.link(Rl.Bodies.pad(Con{b, ordered}, gaps), Lk.Bodies.places(Rl.Bodies.pad(Con{b, ordered}, gaps)), ls), m, 5)) ->
  Ly.BodiesIn(Con{b, tail}, Re.Nums{Lk.Bodies.places(Rl.Bodies.pad(Con{b, ordered}, gaps)), ls}, m):
  +xs = {Con{b, tail} : Bodies()}
  +ys = {Con{b, ordered} : Bodies()}
  +keep = {Rl.Order.keep{b, tail, ordered, {==}, {==}, order} : Rl.Order<xs, ys>}
  +placed = Rl.Bodies.pad(ys, gaps)
  +n = {Re.Nums{Lk.Bodies.places(placed), ls} : Re.Nums}
  Mv.inside.order(xs, ys, keep, n, m,
    Mv.inside.pad(ys, gaps, n, m,
      Ly.bodies.link.places(placed, ls, m, Mv.length.pad(ys, gaps, Mv.length.order(xs, ys, keep, hlen)), Mv.distinct.pad(ys, gaps, Mv.distinct.order(xs, ys, keep, hdist)), hc)))

# Rl.Boot is the boot of the fresh link
def Regs() -> List<&2, Nt.Wd>: Lk.Box.regs(Lk.Box{})

def All(+top: U32, +c: Rp.Source, +regs: List<&2, Nt.Wd>) -> Bodies():
  Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(top)), Lk.Fn.boot(), 0n), Con{Turn(), Ls.Source.bodies(c)}}

def moved.at(+c: Rp.Source, +ds: List<&2, Nat>, +w: Bytes(), +top: Nat, +etop: {top == Lk.Bodies.top(Ls.Source.bodies(c), 8n) : Nat},
  +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  +ht8: Li.Le(8n, top), hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c), top), +ht24: {N.fits(Nu.n24(), top) == True{} : Bool},
  hlfit: {Lk.Labels.fit(Lk.Labels.of(All(U32.from_nat(top), c, Regs()), Lb.Labels.none())) == True{} : Bool}, +hdist: Ln.DistinctKeys(All(U32.from_nat(top), c, Regs())),
  +ordered: Bodies(), +order: Rl.Order<Con{Turn(), Ls.Source.bodies(c)}, ordered>, +gaps: List<&2, Nat>, +code: List<&2, U32>,
  +ec: {Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Rl.Bodies.pad(Con{Rl.Boot(U32.from_nat(top)), ordered}, gaps), Lk.Bodies.places(Rl.Bodies.pad(Con{Rl.Boot(U32.from_nat(top)), ordered}, gaps)),
    Labels(U32.from_nat(top), Con{Turn(), Ls.Source.bodies(c)}))) == code : List<&2, U32>},
  ef: Dp.CodeFits(code), ew: {w == Ls.Code.bytes(Ma.Machine.words(), code) : Bytes()}) -> Ss.CompiledProg(c, ds, w):
  +b = Rl.Boot(U32.from_nat(top))
  +tail = {Con{Turn(), Ls.Source.bodies(c)} : Bodies()}
  +placed = Rl.Bodies.pad(Con{b, ordered}, gaps)
  +ps = Lk.Bodies.places(placed)
  +ls = Labels(U32.from_nat(top), tail)
  +linked = Lk.Bodies.link(placed, ps, ls)
  +two = U32.mul(2, U32.from_nat(top))
  +hlim = {(%Equal.sym(List<&2, U32>, Bt.EntryCode(two, linked), code, ec) : Dp.CodeFits(_); ef) : Dp.CodeFits(Bt.EntryCode(two, linked))}
  +m = Sv.Spirv.first(Bt.EntryCode(two, linked))
  (Regs(), (top, (ps, (ls, (linked, ({==}, (etop, (boots.pad(b, ordered, gaps, ps, ls),
    Ss.compiled.prog.at(c, ds, w, top, b, Turn(), ps, ls, linked, valid, {==}, {==},
      inside(b, tail, ordered, gaps, ls, m, order, Ss.bodies.len.at(Regs(), top, c), hdist, Ss.code.drop5(two, linked, m, Dp.first.code(Bt.EntryCode(two, linked), hlim))),
      (%Equal.sym(List<&2, U32>, Bt.EntryCode(two, linked), code, ec) : {w == Ls.Code.bytes(Ma.Machine.words(), _) : Bytes()}; ew),
      hlim, ht8, hlocs, ht24, hlfit, hdist)))))))))

def moved.code(+code: List<&2, U32>, +w: Bytes(), ew: {w == C.Code.bytes.box(Lk.Box{}, code) : Bytes()}) -> {w == Ls.Code.bytes(Ma.Machine.words(), code) : Bytes()}:
  Equal.trans(Bytes(), w, C.Code.bytes.box(Lk.Box{}, code), Ls.Code.bytes(Ma.Machine.words(), code), ew,
    Equal.trans(Bytes(), C.Code.bytes.box(Lk.Box{}, code), Ls.Code.bytes.box(Lk.Box{}, code), Ls.Code.bytes(Ma.Machine.words(), code),
      Equal.sym(Bytes(), Ls.Code.bytes.box(Lk.Box{}, code), C.Code.bytes.box(Lk.Box{}, code), St.code.bytes.box.same(Lk.Box{}, code)), Dp.code.bytes.box.eq.of(Lk.Box{}, code)))

def moved.of(+c: Rp.Source, +ds: List<&2, Nat>, +w: Bytes(), +top: Nat, +etop: {top == Lk.Bodies.top(Ls.Source.bodies(c), 8n) : Nat},
  +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  +ht8: Li.Le(8n, top), hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c), top), +ht24: {N.fits(Nu.n24(), top) == True{} : Bool},
  hlfit: {Lk.Labels.fit(Lk.Labels.of(All(U32.from_nat(top), c, Regs()), Lb.Labels.none())) == True{} : Bool}, +hdist: Ln.DistinctKeys(All(U32.from_nat(top), c, Regs())),
  p: Placed(U32.from_nat(top), Con{Turn(), Ls.Source.bodies(c)}, w)) -> Ss.CompiledProg(c, ds, w):
  (+ordered, (+order, (+gaps, (+placed, (+ep, (+code, (ec, (ef, ew)))))))) = p
  +t = U32.from_nat(top)
  +ls = Labels(t, Con{Turn(), Ls.Source.bodies(c)})
  +xs = Rl.Bodies.pad(Con{Rl.Boot(t), ordered}, gaps)
  moved.at(c, ds, w, top, etop, valid, ht8, hlocs, ht24, hlfit, hdist, ordered, order, gaps, code,
    (%ep : {Bt.EntryCode(U32.mul(2, t), Lk.Bodies.link(_, Lk.Bodies.places(_), ls)) == code : List<&2, U32>};
      K.some.inj(List<&2, U32>, Bt.EntryCode(U32.mul(2, t), Lk.Bodies.link(placed, Lk.Bodies.places(placed), ls)), code, ec)),
    code.fits(code, ef), moved.code(code, w, ew))

def moved.regs(+c: Rp.Source, +ds: List<&2, Nat>, +w: Bytes(), +regs: List<&2, Nt.Wd>, +top: Nat, +etop: {top == Lk.Bodies.top(Ls.Source.bodies(c), 8n) : Nat},
  +eregs: {regs == Regs() : List<&2, Nt.Wd>}, +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  +ht8: Li.Le(8n, top), hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c), top), +ht24: {N.fits(Nu.n24(), top) == True{} : Bool},
  hlfit: {Lk.Labels.fit(Lk.Labels.of(All(U32.from_nat(top), c, regs), Lb.Labels.none())) == True{} : Bool}, hdist: Ln.DistinctKeys(All(U32.from_nat(top), c, regs)),
  p: Placed(U32.from_nat(top), Con{Turn(), Ls.Source.bodies(c)}, w)) -> Ss.CompiledProg(c, ds, w):
  moved.of(c, ds, w, top, etop, valid, ht8, hlocs, ht24,
    (%eregs : {Lk.Labels.fit(Lk.Labels.of(All(U32.from_nat(top), c, _), Lb.Labels.none())) == True{} : Bool}; hlfit),
    (%eregs : Ln.DistinctKeys(All(U32.from_nat(top), c, _)); hdist), p)

# FACT: a moved program is one that the session proof takes. v: the fresh one
def moved.prog(+c: Rp.Source, +ds: List<&2, Nat>, +most: U32, +v: Bytes(), +w: Bytes(), +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c, most) == Some{v} : Maybe<&2, Bytes()>}, +p: Placed(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)), Con{Turn(), Ls.Source.bodies(c)}, w)) -> Ss.CompiledProg(c, ds, w):
  Ss.with.source.bytes(Ss.CompiledProg(c, ds, w), c, most, v, Dp.source.bytes.of(c, most, v, made),
    +code => hc => _ => _ =>
      Ss.with.prog.ok.closed(Ss.CompiledProg(c, ds, w), Ls.Source.bodies(c), most, code, Pk.program.code.ok(Ls.Source.bodies(c), most, code, hc),
        +regs => +lim => eregs => hpok =>
          Ss.with.prog.ok.of(Ss.CompiledProg(c, ds, w), Ls.Source.bodies(c), All(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)), c, regs), most, lim, code, hpok,
            +ht8 => hlocs => +ht24 => hlfit => hdist => _ =>
              moved.regs(c, ds, w, regs, Lk.Bodies.top(Ls.Source.bodies(c), 8n), {==}, eregs, valid, ht8, hlocs, ht24, hlfit, hdist, p))))

def compiled.if(+c: Rp.Source, +ds: List<&2, Nat>, +w: Bytes(), +most: U32, +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  h: Either<&2, &2, {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, Bytes()>},
    Sigma<&2, &2, Bytes(), v => K.P2({Ls.Source.bytes(c, most) == Some{v} : Maybe<&2, Bytes()>}, Placed(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)), Con{Turn(), Ls.Source.bodies(c)}, w))>>) -> Ss.CompiledProg(c, ds, w):
  match h:
    case Inl{made}:
      Ss.compiled.prog.of(c, ds, most, w, valid, made)
    case Inr{Tuple{+v, Tuple{made, +p}}}:
      moved.prog(c, ds, most, v, w, valid, made, p)

# FACT: so is each program that Coded speaks of
def compiled(+c: Rp.Source, +ds: List<&2, Nat>, +w: Bytes(), +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, h: Coded(c, w)) -> Ss.CompiledProg(c, ds, w):
  (+most, q) = h
  compiled.if(c, ds, w, most, valid, q)
