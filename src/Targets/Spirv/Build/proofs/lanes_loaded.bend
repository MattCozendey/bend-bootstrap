# The program in buffer 3 is that of the compiler
# ===============================================
#
# Loaded of lanes_program.bend says what buffer 3 has. lanes_made_runs.bend speaks of the code that the compiler gives. Here the one follows from the other.
#
# ps are the homes with their blocks joined, as the lanes run them. Select joins them once, so the lists of lanes_source.bend begin before that.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/boot_line.bend as Ln
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/session.bend as Sn
import ../impl.bend as Bui
import ../group.bend as Bg
import ./lanes_boot.bend as Lo
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_marks_host.bend as Ho
import ./lanes_words.bend as Lw
import ../../Link/impl.bend as Li
import ../../Link/proofs/turn.bend as Tu
import ./lanes_walked.bend as Lk
import ./lanes_source.bend as Ls
import ./lanes_front.bend as Lf
import ./lanes_linked.bend as Lk2
import ./lanes_session.bend as Se
import ./lanes_program.bend as Pr
import ./lanes_made_runs.bend as Mr

def Bs() -> Data:
  List<&2, Cd.Body>

# The text
# --------

# marks that are there
def There(+ms: Re.Marks()) -> Re.Marks():
  Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}

# THE CODE IS THAT OF THE PROGRAM q WITH THE LAYOUT y. bs: what the linker gets, the bodies of q with their marks. The places, the labels and the registers are those of bs
def Made(+bs: Bs(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +code: List<&2, U32>, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>) -> Data:
  Gc.And(Gc.And(Lk2.Coded(bs, True{}, code), Se.Of(Pr.Source(y, st, ps), bs, True{}, There(ms))),
    Gc.And(Gc.And({n == Lk2.Nums(bs, True{}, ms) : Re.Nums}, {ms == Pr.Marks(y, st, ps) : Lw.Marks()}), Gc.And({top == Lk2.Top(bs) : Nat}, {two == Nat.double(top) : Nat})))

def Linked(+n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +code: List<&2, U32>, q: Fs.Prog) -> Data:
  match q:
    case Fs.Prog{+st, +ps}:
      Hp.Ex(Bs(), bs => Made(bs, n, y, top, two, ms, code, st, ps))

# Joined homes
# ------------

def both(ps: List<&2, Fs.Part>) -> {Ls.Parts.both(ps) == Pr.Parts.both(Js.Parts.join(~Tune.limits(), ps)) : List<&2, Nt.Part>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(List<&2, Nt.Part>, List<&2, Nt.Part>, z => Con{Nt.Part{h, Lh.Funs.both(Sl.Home.blocks(~Tune.limits(), bs))}, z}, Ls.Parts.both(rest), Pr.Parts.both(Js.Parts.join(~Tune.limits(), rest)), both(rest))

def homes(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks()) ->
  {Lh.Homes.of(ps, Bui.Funs.bodies(Rl.Runtime.funs(y), Bui.Funs.bodies(Sl.Blocks.sel(st), Nil{}))) == Pr.Homes(Js.Parts.join(~Tune.limits(), ps), y, st) : List<&2, Lb.Home>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(List<&2, Lb.Home>, List<&2, Lb.Home>, z => Con{Lh.Home.of(h, Sl.Home.blocks(~Tune.limits(), bs)), z}, Lh.Homes.of(rest, Bui.Funs.bodies(Rl.Runtime.funs(y), Bui.Funs.bodies(Sl.Blocks.sel(st), Nil{}))), Pr.Homes(Js.Parts.join(~Tune.limits(), rest), y, st), homes(rest, y, st))

# the program of the book that the lanes run
def Joined(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Fs.Prog:
  Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs))

def St(+n: Nat, +ds: List<&2, Bk.Def>) -> Pr.Blocks():
  Sl.Home.blocks(~Tune.limits(), Lk.Start(n, ds))

def Ps(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Fs.Part>:
  Js.Parts.join(~Tune.limits(), Lk.Homes.parts(hs, n, ds))

def joined(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {Fs.Prog{St(n, ds), Ps(n, ds, hs)} == Joined(n, ds, hs) : Fs.Prog}:
  {==}

# LEMMA: the marks of `made` are those that the state says
def marks(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {Mr.Marks(Mr.Rts(), n, ds, hs) == There(Pr.Marks(Bg.Layout(), St(n, ds), Ps(n, ds, hs))) : Re.Marks()}:
  Equal.cong(List<&2, Lb.Home>, Re.Marks(), z => There(Lb.Homes.marks(z)), Lf.Plain(Mr.Rts(), n, ds, hs), Pr.Homes(Ps(n, ds, hs), Bg.Layout(), St(n, ds)), homes(Lk.Homes.parts(hs, n, ds), Bg.Layout(), St(n, ds)))

# LEMMA: and so is its source
def source(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> {Lf.Source(Mr.Rts(), n, ds, hs) == Pr.Source(Bg.Layout(), St(n, ds), Ps(n, ds, hs)) : Rp.Source}:
  Equal.cong(List<&2, Nt.Part>, Rp.Source, z => Rp.Source{Mr.Rts(), Sl.Blocks.sel(St(n, ds)), z}, Ls.Parts.both(Lk.Homes.parts(hs, n, ds)), Pr.Parts.both(Ps(n, ds, hs)), both(Lk.Homes.parts(hs, n, ds)))

# The compiler
# ------------

def Got(+n: Nat, +ds: List<&2, Bk.Def>) -> Bs():
  Mr.Got(Mr.Rts(), n, ds)

def MarksOf(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Lw.Marks():
  Pr.Marks(Bg.Layout(), St(n, ds), Ps(n, ds, hs))

# hs is a program of the book, and the code is that of this program
def Links(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>) -> Data:
  Hp.Ex(List<&2, Nt.Home>, hs => Gc.And(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    Linked(Lk2.Nums(Got(n, ds), True{}, MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Got(n, ds)), Nat.double(Lk2.Top(Got(n, ds))), MarksOf(n, ds, hs), code, Joined(n, ds, hs))))

def of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, h: Se.Of(Lf.Source(Mr.Rts(), n, ds, hs), Got(n, ds), True{}, Mr.Marks(Mr.Rts(), n, ds, hs))) ->
  Se.Of(Pr.Source(Bg.Layout(), St(n, ds), Ps(n, ds, hs)), Got(n, ds), True{}, There(MarksOf(n, ds, hs))):
  %source(n, ds, hs) : Se.Of(_, Got(n, ds), True{}, There(MarksOf(n, ds, hs)))
  %marks(n, ds, hs) : Se.Of(Lf.Source(Mr.Rts(), n, ds, hs), Got(n, ds), True{}, _)
  h

def linked.of(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>, +e: Lk2.Coded(Got(n, ds), True{}, code),
  w: Lf.Linked(Mr.Rts(), n, ds, Lk2.Places(Got(n, ds), True{}), Lk2.Labels(Got(n, ds), True{}), Nt.Fn.rt{0n})) -> Links(n, ds, code):
  (+hs, (+ok, f)) = w
  (hs, (ok, (Got(n, ds), ((e, of(n, ds, hs, Mr.of(Mr.Rts(), n, ds, hs, True{}, Lf.runtime.of(Bg.Layout()), ok, f))), (({==}, {==}), ({==}, {==}))))))

# LAW: the code that the compiler makes for many lanes is that of a program of the book, with its blocks joined
def linked(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>, +e: Lk2.Coded(Got(n, ds), True{}, code)) -> Links(n, ds, code):
  linked.of(n, ds, code, e, Lf.linked(Mr.Rts(), n, ds, Lk2.Places(Got(n, ds), True{}), Lk2.Labels(Got(n, ds), True{}), Nt.Fn.rt{0n}, Lf.runtime.of(Bg.Layout())))

# The memory
# ----------

def env.at(+c: Rp.Source, +os: List<&2, Nat>, +bs: Bs(), +ms: Re.Marks(), +code: List<&2, U32>, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Se.Prog(c), os) == True{} : Bool}, +o: Se.Of(c, bs, True{}, ms), x: Lk2.Fits(bs, True{}, code)) ->
  Ic.ProgEnv(c, os, Lk2.Top(bs), Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), ms, Sv.Spirv.first(code)):
  ((+t24, +fits), (+e, (+d, +fit))) = x
  +nn = Lk2.Nums(bs, True{}, ms)
  Se.env.of(c, os, bs, True{}, ms, Sv.Spirv.first(code), valid, t24, o, d, Nu.labels.program(Lk2.All(bs, True{}), ms, Lk2.Places(bs, True{}), fit),
    K.p2.snd(De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), nn, Nil{}), Sv.Spirv.first(code), Lk2.TurnAt(bs, True{})), Sigma<&2, &2, U32, at => K.P2(Ly.BodiesCode(bs, nn, Sv.Spirv.first(code), at), Nu.PlacesAt(bs, at, nn))>,
      Se.placed(bs, True{}, ms, Sv.Spirv.first(code), Fr.lens(Ly.Source.here(nn, c), bs, nn, o, Fr.source.full(c, nn)), d, (%e : De.Code(_, Sv.Spirv.first(code), 0); Dp.first.code(code, fits)))))

# LEMMA: the first buffers have the program
def env(+c: Rp.Source, +os: List<&2, Nat>, +bs: Bs(), +ms: Re.Marks(), +code: List<&2, U32>, +valid: {Va.Program.is_valid(Re.Marks.has_host(ms), Se.Prog(c), os) == True{} : Bool}, +o: Se.Of(c, bs, True{}, ms),
  +e: Lk2.Coded(bs, True{}, code)) -> Ic.ProgEnv(c, os, Lk2.Top(bs), Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), ms, Sv.Spirv.first(code)):
  env.at(c, os, bs, ms, code, valid, o, Lk2.code.is(bs, True{}, code, e))

# LEMMA: and the function Turn.out
def turn.to(+bs: Bs(), +ms: Re.Marks(), +m: Mm.Buffers, +v: Mm.Buffers, +s3: Bl.Same3(m, v), h: K.P2(De.Code(De.Link.words(Ly.Body.ws(Lk2.Turn()), Lk2.Nums(bs, True{}, ms), Nil{}), m, Lk2.TurnAt(bs, True{})), Re.Place.at(Lk2.Nums(bs, True{}, ms), Li.Fn.turn(), Lk2.TurnAt(bs, True{})))) ->
  Pr.Turn.in(Lk2.Nums(bs, True{}, ms), v):
  (x, p) = h
  +at = Lk2.TurnAt(bs, True{})
  (at, (p, Bl.block.same3(Tu.Out.xs(Li.Turn.out()), Lk2.Nums(bs, True{}, ms), m, v, U32.add(at, 1), U32.add(U32.add(at, 1), 76), s3, Se.turn.block(Lk2.Nums(bs, True{}, ms), m, at, x))))

def turn.at(+c: Rp.Source, +bs: Bs(), +m0: Re.Marks(), +ms: Re.Marks(), +code: List<&2, U32>, +v: Mm.Buffers, +s3: Bl.Same3(Sv.Spirv.first(code), v), +o: Se.Of(c, bs, True{}, m0), x: Lk2.Fits(bs, True{}, code)) -> Pr.Turn.in(Lk2.Nums(bs, True{}, ms), v):
  ((_, +fits), (+e, (+d, _))) = x
  +nn = Lk2.Nums(bs, True{}, m0)
  turn.to(bs, ms, Sv.Spirv.first(code), v, s3, Se.turn.placed(bs, True{}, ms, Sv.Spirv.first(code), Fr.lens(Ly.Source.here(nn, c), bs, nn, o, Fr.source.full(c, nn)), d, (%e : De.Code(_, Sv.Spirv.first(code), 0); Dp.first.code(code, fits))))

def host(+y: Rt.Layout, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +ms: Re.Marks(), e: {ms == Pr.Marks(y, st, ps) : Re.Marks()}) -> {Re.Marks.has_host(There(ms)) == True{} : Bool}:
  %Equal.sym(Re.Marks(), ms, Pr.Marks(y, st, ps), e) : {Re.Marks.has_host(There(_)) == True{} : Bool}
  Ho.homes(Pr.Homes(ps, y, st))

def loaded.of(+bs: Bs(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +code: List<&2, U32>, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +lim: Gc.Lim, +max: Nat, +os: List<&2, Nat>, +v: Mm.Buffers,
  +valid: {Va.Program.is_valid(True{}, Se.Prog(Pr.Source(y, st, ps)), os) == True{} : Bool}, +s3: Bl.Same3(Sv.Spirv.first(code), v), h: Made(bs, n, y, top, two, ms, code, st, ps)) ->
  Pr.Loaded(Ss.Fix{y, lim, max, st, ps}, Fs.Prog.blocks(Fs.Prog{st, ps}), n, y, top, two, ms, v):
  ((+e, +o), ((+en, +em), (+et, +ew))) = h
  +c = Pr.Source(y, st, ps)
  %Equal.sym(Re.Nums, n, Lk2.Nums(bs, True{}, ms), en) : Pr.Loaded(Ss.Fix{y, lim, max, st, ps}, Fs.Prog.blocks(Fs.Prog{st, ps}), _, y, top, two, ms, v)
  (({==}, {==}), ((em, {==}), ((ew, turn.at(c, bs, There(ms), ms, code, v, s3, o, Lk2.code.is(bs, True{}, code, e))), (os, (%Equal.sym(Nat, top, Lk2.Top(bs), et) : Ic.ProgEnv(c, os, _, Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), There(ms), v);
    Sn.prog_env.same3(c, os, Lk2.Top(bs), Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), There(ms), Sv.Spirv.first(code), v, s3, env(c, os, bs, There(ms), code, Mr.valid.host(Se.Prog(c), os, There(ms), host(y, st, ps, ms, em), valid), o, e)))))))

# LAW: buffers whose buffer 3 is that of the start have the program, if its source is valid
def loaded(+n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +code: List<&2, U32>, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +lim: Gc.Lim, +max: Nat, +os: List<&2, Nat>, +v: Mm.Buffers,
  +valid: {Va.Program.is_valid(True{}, Se.Prog(Pr.Source(y, st, ps)), os) == True{} : Bool}, +s3: Bl.Same3(Sv.Spirv.first(code), v), h: Linked(n, y, top, two, ms, code, Fs.Prog{st, ps})) ->
  Pr.Loaded(Ss.Fix{y, lim, max, st, ps}, Fs.Prog.blocks(Fs.Prog{st, ps}), n, y, top, two, ms, v):
  (+bs, m) = h
  loaded.of(bs, n, y, top, two, ms, code, st, ps, lim, max, os, v, valid, s3, m)

# All of it
# ---------

# the source of the program q of the book, as the state says it
def Src(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Rp.Source:
  Pr.Source(Bg.Layout(), St(n, ds), Ps(n, ds, hs))

# in each memory that has the code, the program is there. lim, max: the limits that the run has
def Stays(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +code: List<&2, U32>) -> Type:
  @+lim: Gc.Lim -> @+max: Nat -> @+v: Mm.Buffers -> Bl.Same3(Sv.Spirv.first(code), v) ->
    Pr.Loaded(Ss.Fix{Bg.Layout(), lim, max, St(n, ds), Ps(n, ds, hs)}, Fs.Prog.blocks(Joined(n, ds, hs)), Lk2.Nums(Got(n, ds), True{}, MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Got(n, ds)), Nat.double(Lk2.Top(Got(n, ds))), MarksOf(n, ds, hs), v)

# one program hs of the book: the code is that of hs (Linked), it does on one lane what hs says in Native (Runs), and the buffers have it (Loaded)
def Whole(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<List<&2, Nt.Home>, hs => Gc.And(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    Gc.And(Linked(Lk2.Nums(Got(n, ds), True{}, MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Got(n, ds)), Nat.double(Lk2.Top(Got(n, ds))), MarksOf(n, ds, hs), code, Joined(n, ds, hs)),
      Se.Runs(Src(n, ds, hs), Got(n, ds), True{}, There(MarksOf(n, ds, hs)), code, nf, rounds, grows, i, qs, most))) & Stays(n, ds, hs, code)>

def valid.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +os: List<&2, Nat>, h: {Va.Program.is_valid(True{}, Se.Prog(Lf.Source(Mr.Rts(), n, ds, hs)), os) == True{} : Bool}) -> {Va.Program.is_valid(True{}, Se.Prog(Src(n, ds, hs)), os) == True{} : Bool}:
  %source(n, ds, hs) : {Va.Program.is_valid(True{}, Se.Prog(_), os) == True{} : Bool}
  h

def whole.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +os: List<&2, Nat>, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +valid: {Va.Program.is_valid(True{}, Se.Prog(Src(n, ds, hs)), os) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +e: Lk2.Coded(Got(n, ds), True{}, code),
  +l: Linked(Lk2.Nums(Got(n, ds), True{}, MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Got(n, ds)), Nat.double(Lk2.Top(Got(n, ds))), MarksOf(n, ds, hs), code, Joined(n, ds, hs)),
  +o: Se.Of(Src(n, ds, hs), Got(n, ds), True{}, There(MarksOf(n, ds, hs)))) -> Whole(n, ds, code, nf, rounds, grows, i, qs, most):
  (hs, ((ok, (l, Se.runs(Src(n, ds, hs), os, Got(n, ds), True{}, There(MarksOf(n, ds, hs)), nf, rounds, grows, i, qs, most, code, host(Bg.Layout(), St(n, ds), Ps(n, ds, hs), MarksOf(n, ds, hs), {==}), hm,
      Mr.valid.host(Se.Prog(Src(n, ds, hs)), os, There(MarksOf(n, ds, hs)), host(Bg.Layout(), St(n, ds), Ps(n, ds, hs), MarksOf(n, ds, hs), {==}), valid), o, e))),
    +lim => +max => +v => +s3 => loaded(Lk2.Nums(Got(n, ds), True{}, MarksOf(n, ds, hs)), Bg.Layout(), Lk2.Top(Got(n, ds)), Nat.double(Lk2.Top(Got(n, ds))), MarksOf(n, ds, hs), code, St(n, ds), Ps(n, ds, hs), lim, max, os, v, valid, s3, l)))

def whole.of(+n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  valid: Mr.Valid(Mr.Rts(), n, ds, os), +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Got(n, ds), True{}, code),
  w: Lf.Linked(Mr.Rts(), n, ds, Lk2.Places(Got(n, ds), True{}), Lk2.Labels(Got(n, ds), True{}), Nt.Fn.rt{0n})) -> Whole(n, ds, code, nf, rounds, grows, i, qs, most):
  (+hs, (+ok, f)) = w
  +o = {of(n, ds, hs, Mr.of(Mr.Rts(), n, ds, hs, True{}, Lf.runtime.of(Bg.Layout()), ok, f)) : Se.Of(Src(n, ds, hs), Got(n, ds), True{}, There(MarksOf(n, ds, hs)))}
  whole.at(n, ds, hs, os, code, nf, rounds, grows, i, qs, most, ok, valid.of(n, ds, hs, os, valid(hs)(ok)), hm, e, (Got(n, ds), ((e, o), (({==}, {==}), ({==}, {==})))), o)

# LAW: `made` of lanes_made_runs.bend, Linked and Loaded are true of one program of the book. The premises are those of `made`
def whole(+n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  valid: Mr.Valid(Mr.Rts(), n, ds, os), +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Got(n, ds), True{}, code)) ->
  Whole(n, ds, code, nf, rounds, grows, i, qs, most):
  whole.of(n, ds, os, code, nf, rounds, grows, i, qs, most, valid, hm, e, Lf.linked(Mr.Rts(), n, ds, Lk2.Places(Got(n, ds), True{}), Lk2.Labels(Got(n, ds), True{}), Nt.Fn.rt{0n}, Lf.runtime.of(Bg.Layout())))
