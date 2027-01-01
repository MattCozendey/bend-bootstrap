# roles: the table of names has each label of a turn, and of a place in a run
# ===========================================================================
#
# FACT start, asks: a turn starts with labels of the table, and so does the function that a request keeps for the next turn. FACT places: the frame at a
# path of a run has only labels of the table, and FACT offers: so has what goes over from it.

import Base
import ./label_in.bend as H
import ./label_vals.bend as V
import ./label_steps.bend as St
import ./label_table.bend as Lt
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/val_kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../Pair/partner.bend as Pa

def Bytes() -> Data:
  List<&2, Word(8n)>

# Turns
# -----

def bytes.in(i: Bytes(), +ks: H.Ks(), +ps: H.Base(ks)) -> V.Ok(Fs.Bytes.val(i), ks):
  match i:
    case Nil{}:
      K.and.i(H.mem(ks, Pg.Program.name.nil()), True{}, H.base.at(2n, Pg.Program.name.nil(), ks, {==}, ps), {==})
    case Con{b, +rest}:
      K.and.i(H.mem(ks, Pg.Program.name.con()), Bool.and(True{}, Bool.and(H.Val.has(Fs.Bytes.val(rest), ks), True{})), H.base.at(3n, Pg.Program.name.con(), ks, {==}, ps),
        K.and.i(H.Val.has(Fs.Bytes.val(rest), ks), True{}, bytes.in(rest, ks, ps), {==}))

def start.in(k: Maybe<&2, Fl.Val>, +i: Bytes(), +ks: H.Ks(), +ps: H.Base(ks), h: R.True(V.May.in(k, ks))) -> R.True(H.State.has(Fs.Turn.start(k, i), ks)):
  match k h:
    case None{} _:
      K.and.i(Bool.and(H.Val.has(Fs.Bytes.val(i), ks), True{}), True{}, K.and.i(H.Val.has(Fs.Bytes.val(i), ks), True{}, bytes.in(i, ks, ps), {==}), {==})
    case Some{+f} h:
      K.and.i(Bool.and(H.Val.has(f, ks), Bool.and(H.Val.has(Fs.Bytes.val(i), ks), True{})), True{},
        K.and.i(H.Val.has(f, ks), Bool.and(H.Val.has(Fs.Bytes.val(i), ks), True{}), h, K.and.i(H.Val.has(Fs.Bytes.val(i), ks), True{}, bytes.in(i, ks, ps), {==})), {==})

# the function that a turn leaves
def Turn.has(t: Fs.Turn, +ks: H.Ks()) -> Bool:
  match t:
    case Fs.Turn.ask{_, k}:
      H.Val.has(k, ks)
    case _:
      True{}

def Live.has(m: Maybe<&2, Fs.Live>, +ks: H.Ks()) -> Bool:
  match m:
    case Some{Fs.Live{a, b}}:
      Bool.and(H.Val.has(a, ks), H.Val.has(b, ks))
    case None{}:
      True{}

def live.two(t: Maybe<&2, Fl.Two>, +ks: H.Ks(), h: R.True(V.Two.in(t, ks))) -> R.True(Live.has(Fs.Two.live(t), ks)):
  match t h:
    case Some{Fl.Two{Bk.Quan.Q1{}, a, b}} h:
      h
    case Some{Fl.Two{Bk.Quan.Q0{}, a, b}} _:
      {==}
    case Some{Fl.Two{Bk.Quan.Q2{}, a, b}} _:
      {==}
    case None{} _:
      {==}

def live.in(+v: Fl.Val, +ks: H.Ks(), +ps: H.Base(ks), h: V.Ok(v, ks)) -> R.True(Live.has(Fs.Val.live(v), ks)):
  live.two(Fl.Val.two(v), ks, V.two.in(v, ks, ps, h))

def ask.if(ok: Bool, req: Maybe<&2, Bytes()>, +k: Fl.Val, +ks: H.Ks(), h: V.Ok(k, ks)) -> R.True(Turn.has(Fs.Ask.if(ok, req, k), ks)):
  match ok req:
    case True{} Some{_}:
      h
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def ask.end(+d: Bool, +req: Fl.Val, r: Maybe<&2, Fs.Live>, +ks: H.Ks(), h: R.True(Live.has(r, ks))) -> R.True(Turn.has(Fs.Ask.end(d, req, r), ks)):
  match r h:
    case Some{Fs.Live{+k, Fl.Val.lab{+u}}} +h:
      ask.if(Bool.and(d, Sd.Name.is_eq(u, Pg.Program.name.unit())), Fs.Val.bytes(req), k, ks, K.and.l(H.Val.has(k, ks), H.mem(ks, u), h))
    case Some{Fs.Live{_, Fl.Val.rfl{}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.opq{}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.tup{_, _, _}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.ctor{_, _}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.nat{_}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.u32{_}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.word{_, _}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.odd{_}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.fun{_, _}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.exp{_, _}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.nil{}}} _:
      {==}
    case Some{Fs.Live{_, Fl.Val.con{_, _}}} _:
      {==}
    case None{} _:
      {==}

def ask.fields(+d: Bool, r: Maybe<&2, Fs.Live>, +ks: H.Ks(), +ps: H.Base(ks), h: R.True(Live.has(r, ks))) -> R.True(Turn.has(Fs.Ask.fields(d, r), ks)):
  match r h:
    case Some{Fs.Live{+req, +b}} +h:
      ask.end(d, req, Fs.Val.live(b), ks, live.in(b, ks, ps, K.and.r(H.Val.has(req, ks), H.Val.has(b, ks), h)))
    case None{} _:
      {==}

def ask.in(r: Maybe<&2, Fs.Live>, +ks: H.Ks(), +ps: H.Base(ks), h: R.True(Live.has(r, ks))) -> R.True(Turn.has(Fs.Val.ask(r), ks)):
  match r h:
    case Some{Fs.Live{Fl.Val.lab{+j}, +b}} +h:
      ask.fields(Sd.Name.is_eq(j, Sn.Session.name.do()), Fs.Val.live(b), ks, ps, live.in(b, ks, ps, K.and.r(H.mem(ks, j), H.Val.has(b, ks), h)))
    case Some{Fs.Live{Fl.Val.rfl{}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.opq{}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.tup{_, _, _}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.ctor{_, _}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.nat{_}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.u32{_}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.word{_, _}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.odd{_}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.fun{_, _}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.exp{_, _}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.nil{}, _}} _:
      {==}
    case Some{Fs.Live{Fl.Val.con{_, _}, _}} _:
      {==}
    case None{} _:
      {==}

def turn.of(bs: Maybe<&2, Bytes()>, +v: Fl.Val, +ks: H.Ks(), +ps: H.Base(ks), h: V.Ok(v, ks)) -> R.True(Turn.has(Fs.Val.turn.of(bs, v), ks)):
  match bs:
    case Some{_}:
      {==}
    case None{}:
      ask.in(Fs.Val.live(v), ks, ps, live.in(v, ks, ps, h))

def turn.in(s: Fl.Step, +ks: H.Ks(), +ps: H.Base(ks), h: St.Step.in(s, ks)) -> R.True(Turn.has(Fs.Step.turn(s), ks)):
  match s h:
    case Fl.Step.next{_} _:
      {==}
    case Fl.Step.done{+v} h:
      turn.of(Fs.Val.bytes(v), v, ks, ps, h)
    case Fl.Step.stuck{} _:
      {==}
    case Fl.Step.wrong{} _:
      {==}

# FACT
def start(k: Maybe<&2, Fl.Val>, +i: Bytes(), +p: Fs.Prog, h: R.True(V.May.in(k, Lt.Table(p)))) -> Lt.Step.fine(Fl.Step.next{Fs.Turn.start(k, i)}, p):
  start.in(k, i, Lt.Table(p), Lt.base(p), h)

# FACT
def asks(+n: Nat, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: Bytes(), h: R.True(V.May.in(k, Lt.Table(p)))) -> R.True(Turn.has(Fs.Flow.turn(n, Fs.Prog.blocks(p), k, i), Lt.Table(p))):
  +bs = Fs.Prog.blocks(p)
  +ks = Lt.Table(p)
  turn.in(Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}), ks, Lt.base(p),
    St.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}, ks, Lt.base(p), Lt.codes(p), start.in(k, i, ks, Lt.base(p), h)))

# Calls beside a place
# --------------------

def Place.has(m: Maybe<&2, Pa.Place>, +ks: H.Ks()) -> Bool:
  match m:
    case Some{Pa.Place{Fl.Frame{_, vs}, _}}:
      H.Val.has(vs, ks)
    case None{}:
      True{}

def Call.has(m: Maybe<&2, Nc.Beside>, +ks: H.Ks()) -> Bool:
  match m:
    case Some{Nc.Beside{c, e, _, Fl.Frame{_, vs}, _, _}}:
      Bool.and(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Val.has(vs, ks)))
    case None{}:
      True{}

def with.in(ok: Bool, vs: Maybe<&2, Fl.Val>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: List<&2, Fl.Frame>, +ks: H.Ks(), a: R.True(H.Code.has(d, ks)), b: V.Ok(e, ks), h: R.True(V.May.in(vs, ks))) ->
  R.True(Call.has(Nc.Beside.with(ok, vs, g, as, d, e, hs, js), ks)):
  match ok vs h:
    case True{} Some{+ws} h:
      K.and.i(H.Code.has(d, ks), Bool.and(H.Val.has(e, ks), H.Val.has(ws, ks)), a, K.and.i(H.Val.has(e, ks), H.Val.has(ws, ks), b, h))
    case True{} None{} _:
      {==}
    case False{} _ _:
      {==}

def here.in(c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: List<&2, Fl.Frame>, +ks: H.Ks(), +ps: H.Base(ks), +a: R.True(H.Code.has(c, ks)), +b: V.Ok(e, ks)) -> R.True(Call.has(Nc.Beside.here(c, e, hs, js), ks)):
  match c a:
    case Fl.Code.push{+g, +as, +d} +a:
      with.in(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{})), Fl.Atom.vals(e, as), g, as, d, e, hs, js, ks, K.and.r(H.Atoms.has(as, ks), H.Code.has(d, ks), a), b,
        V.atoms.in(as, e, ks, ps, b, K.and.l(H.Atoms.has(as, ks), H.Code.has(d, ks), a)))
    case Fl.Code.op{_, _} _:
      {==}
    case Fl.Code.open{_, _} _:
      {==}
    case Fl.Code.split{_, _, _} _:
      {==}
    case Fl.Code.unpair{_, _} _:
      {==}
    case Fl.Code.pair{_, _, _} _:
      {==}
    case Fl.Code.data{_, _} _:
      {==}
    case Fl.Code.rfl{_, _} _:
      {==}
    case Fl.Code.mat{_, _, _, _} _:
      {==}
    case Fl.Code.norm{_, _} _:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.more{_, _, _} _:
      {==}
    case Fl.Code.num{_, _, _, _} _:
      {==}
    case Fl.Code.test{_, _, _, _, _} _:
      {==}
    case Fl.Code.len{_, _, _} _:
      {==}
    case Fl.Code.at{_, _, _, _, _} _:
      {==}
    case Fl.Code.put{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.ret{_} _:
      {==}
    case Fl.Code.eval{_} _:
      {==}
    case Fl.Code.app{_, _, _} _:
      {==}
    case Fl.Code.apply{_, _, _} _:
      {==}
    case Fl.Code.jump{_, _} _:
      {==}
    case Fl.Code.min{_, _} _:
      {==}
    case Fl.Code.stuck{} _:
      {==}

def or.in(b: Maybe<&2, Nc.Beside>, hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Maybe<&2, Nc.Beside>, +ks: H.Ks(), h: R.True(Call.has(b, ks)), f: @+x: Nc.Holes() -> R.True(Call.has(more(x), ks))) ->
  R.True(Call.has(Nc.Beside.or(b, hs, more), ks)):
  match b hs h:
    case Some{_} _ h:
      h
    case None{} Some{+x} _:
      f(x)
    case None{} None{} _:
      {==}

def find.in(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +ks: H.Ks(), +ps: H.Base(ks), +hb: R.True(H.Blocks.has(bs, ks)), +h: St.Step.in(s, ks)) -> R.True(Call.has(Nc.Beside.find(k, bs, s, hs), ks)):
  match k s h:
    case 0n _ _:
      {==}
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +js}} +h:
      +r = K.and.r(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Frames.has(js, ks)), h)
      or.in(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), x => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x), ks,
        here.in(c, e, hs, js, ks, ps, K.and.l(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Frames.has(js, ks)), h), K.and.l(H.Val.has(e, ks), H.Frames.has(js, ks), r)),
        x => find.in(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x, ks, ps, hb, St.step.in(bs, Fl.State{c, e, js}, ks, ps, hb, h)))
    case 1n+_ Fl.Step.done{_} _:
      {==}
    case 1n+_ Fl.Step.stuck{} _:
      {==}
    case 1n+_ Fl.Step.wrong{} _:
      {==}

def beside.in(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +ks: H.Ks(), +ps: H.Base(ks), +hb: R.True(H.Blocks.has(bs, ks)), +h: V.Ok(vs, ks)) ->
  R.True(Call.has(Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}), ks)):
  find.in(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs, ks, ps, hb,
    St.ret.in(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}], ks, ps, hb, {==}, K.and.i(H.Val.has(vs, ks), True{}, h, {==})))

def first.in(a: Maybe<&2, Nc.Beside>, b: Maybe<&2, Nc.Beside>, +ks: H.Ks(), h: R.True(Call.has(b, ks))) -> R.True(Call.has(Pa.Beside.first(a, b), ks)):
  match a:
    case None{}:
      h
    case Some{_}:
      {==}

def place.beside(+k: Nat, +bs: List<&2, Fl.Block>, p: Pa.Place, +ks: H.Ks(), +ps: H.Base(ks), +hb: R.True(H.Blocks.has(bs, ks)), +h: R.True(Place.has(Some{p}, ks))) -> R.True(Call.has(Pa.Place.beside(k, bs, p), ks)):
  match p h:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs} +h:
      first.in(Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}), Nc.Frame.beside(1n+k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}), ks, beside.in(1n+k, bs, hs, f, vs, ks, ps, hb, h))

def may.beside(+k: Nat, +bs: List<&2, Fl.Block>, m: Maybe<&2, Pa.Place>, +ks: H.Ks(), +ps: H.Base(ks), +hb: R.True(H.Blocks.has(bs, ks)), h: R.True(Place.has(m, ks))) ->
  R.True(Call.has(Maybe.bind(&2, Pa.Place, Nc.Beside, m, p => Pa.Place.beside(k, bs, p)), ks)):
  match m h:
    case Some{p} h:
      place.beside(k, bs, p, ks, ps, hb, h)
    case None{} _:
      {==}

# Places
# ------

def fork.vals(m: Maybe<&2, Fl.Val>, +f: Nt.Fn, +ks: H.Ks(), h: R.True(V.May.in(m, ks))) -> R.True(Place.has(Maybe.bind(&2, Fl.Val, Pa.Place, m, vs => Some{Pa.Place{Fl.Frame{f, vs}, [0n]}}), ks)):
  match m h:
    case Some{_} h:
      h
    case None{} _:
      {==}

def fork.code(c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ks: H.Ks(), +ps: H.Base(ks), +a: R.True(H.Code.has(c, ks)), +b: V.Ok(e, ks)) -> R.True(Place.has(Pa.Step.fork(Fl.Step.next{Fl.State{c, e, fs}}), ks)):
  match c a:
    case Fl.Code.push{+f, +as, +d} +a:
      fork.vals(Fl.Atom.vals(e, as), f, ks, V.atoms.in(as, e, ks, ps, b, K.and.l(H.Atoms.has(as, ks), H.Code.has(d, ks), a)))
    case Fl.Code.op{_, _} _:
      {==}
    case Fl.Code.open{_, _} _:
      {==}
    case Fl.Code.split{_, _, _} _:
      {==}
    case Fl.Code.unpair{_, _} _:
      {==}
    case Fl.Code.pair{_, _, _} _:
      {==}
    case Fl.Code.data{_, _} _:
      {==}
    case Fl.Code.rfl{_, _} _:
      {==}
    case Fl.Code.mat{_, _, _, _} _:
      {==}
    case Fl.Code.norm{_, _} _:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.more{_, _, _} _:
      {==}
    case Fl.Code.num{_, _, _, _} _:
      {==}
    case Fl.Code.test{_, _, _, _, _} _:
      {==}
    case Fl.Code.len{_, _, _} _:
      {==}
    case Fl.Code.at{_, _, _, _, _} _:
      {==}
    case Fl.Code.put{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.ret{_} _:
      {==}
    case Fl.Code.eval{_} _:
      {==}
    case Fl.Code.app{_, _, _} _:
      {==}
    case Fl.Code.apply{_, _, _} _:
      {==}
    case Fl.Code.jump{_, _} _:
      {==}
    case Fl.Code.min{_, _} _:
      {==}
    case Fl.Code.stuck{} _:
      {==}

def fork.in(s: Fl.Step, +ks: H.Ks(), +ps: H.Base(ks), +h: St.Step.in(s, ks)) -> R.True(Place.has(Pa.Step.fork(s), ks)):
  match s h:
    case Fl.Step.next{Fl.State{+c, +e, +fs}} +h:
      fork.code(c, e, fs, ks, ps, K.and.l(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Frames.has(fs, ks)), h),
        K.and.l(H.Val.has(e, ks), H.Frames.has(fs, ks), K.and.r(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Frames.has(fs, ks)), h)))
    case Fl.Step.done{_} _:
      {==}
    case Fl.Step.stuck{} _:
      {==}
    case Fl.Step.wrong{} _:
      {==}

def after.in(t: Fs.Turn, -go: Fl.Val -> Maybe<&2, Pa.Place>, +ks: H.Ks(), h: R.True(Turn.has(t, ks)), f: @+x: Fl.Val -> V.Ok(x, ks) -> R.True(Place.has(go(x), ks))) -> R.True(Place.has(Pa.Turn.after(t, go), ks)):
  match t h:
    case Fs.Turn.ask{_, +x} h:
      f(x, h)
    case Fs.Turn.halt{_} _:
      {==}
    case Fs.Turn.none{} _:
      {==}
    case Fs.Turn.wrong{} _:
      {==}
    case Fs.Turn.more{} _:
      {==}

def turns.in(turn: Nat, rs: List<&2, Bytes()>, +p: Fs.Prog, +fuel: Nat, +n: Nat, +k: Maybe<&2, Fl.Val>, +i: Bytes(), +h: R.True(V.May.in(k, Lt.Table(p)))) ->
  R.True(Place.has(Pa.Turn.fork(Fs.Prog.blocks(p), fuel, turn, n, k, i, rs), Lt.Table(p))):
  match turn rs:
    case 0n _:
      +bs = Fs.Prog.blocks(p)
      fork.in(Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}), Lt.Table(p), Lt.base(p),
        St.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}, Lt.Table(p), Lt.base(p), Lt.codes(p), start.in(k, i, Lt.Table(p), Lt.base(p), h)))
    case 1n+t Con{+r, +rest}:
      after.in(Fs.Flow.turn(fuel, Fs.Prog.blocks(p), k, i), x => Pa.Turn.fork(Fs.Prog.blocks(p), fuel, t, n, Some{x}, r, rest), Lt.Table(p), asks(fuel, p, k, i, h),
        x => g => turns.in(t, rest, p, fuel, n, Some{x}, r, g))
    case 1n+_ Nil{}:
      {==}

def child.in(+bs: List<&2, Fl.Block>, +n: Nat, b: Maybe<&2, Nc.Beside>, +ks: H.Ks(), +ps: H.Base(ks), +hb: R.True(H.Blocks.has(bs, ks)), +h: R.True(Call.has(b, ks))) -> R.True(Place.has(Pa.Child.fork(bs, n, b), ks)):
  match b h:
    case Some{Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}} +h:
      +r = K.and.r(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Val.has(vs, ks)), h)
      fork.in(Fl.State.run(n, bs, Fl.Step.next{Fl.State{c, e, Nil{}}}), ks, ps, St.run(n, bs, Fl.Step.next{Fl.State{c, e, Nil{}}}, ks, ps, hb,
        K.and.i(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), True{}), K.and.l(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Val.has(vs, ks)), h),
          K.and.i(H.Val.has(e, ks), True{}, K.and.l(H.Val.has(e, ks), H.Val.has(vs, ks), r), {==}))))
    case None{} _:
      {==}

def next.in(b: Maybe<&2, Nc.Beside>, +ks: H.Ks(), +h: R.True(Call.has(b, ks))) -> R.True(Place.has(Pa.Next.fork(b), ks)):
  match b h:
    case Some{Nc.Beside{+c, +e, _, Fl.Frame{_, +vs}, _, _}} +h:
      K.and.r(H.Val.has(e, ks), H.Val.has(vs, ks), K.and.r(H.Code.has(c, ks), Bool.and(H.Val.has(e, ks), H.Val.has(vs, ks)), h))
    case None{} _:
      {==}

# FACT
def places(x: Pa.Path, +p: Fs.Prog, +i: Bytes(), +rs: List<&2, Bytes()>) -> R.True(Place.has(Pa.Path.fork(Fs.Prog.blocks(p), x, i, rs), Lt.Table(p))):
  match x:
    case Pa.Path.turn{+fuel, +turn, +n}:
      turns.in(turn, rs, p, fuel, n, None{}, i, {==})
    case Pa.Path.child{+path, +k, +n}:
      +bs = Fs.Prog.blocks(p)
      child.in(bs, n, Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), Lt.Table(p), Lt.base(p), Lt.codes(p),
        may.beside(k, bs, Pa.Path.fork(bs, path, i, rs), Lt.Table(p), Lt.base(p), Lt.codes(p), places(path, p, i, rs)))
    case Pa.Path.next{+path, +k}:
      +bs = Fs.Prog.blocks(p)
      next.in(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), Lt.Table(p),
        may.beside(k, bs, Pa.Path.fork(bs, path, i, rs), Lt.Table(p), Lt.base(p), Lt.codes(p), places(path, p, i, rs)))

# Offers
# ------

def pick.in(b: Bool, +x: Fl.Val, +ks: H.Ks(), h: V.Ok(x, ks)) -> V.Ok(Bool.pick(Fl.Val, b, x, Fl.Val.opq{}), ks):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def values.in(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +q: Pa.Place, +i: Nat, +ks: H.Ks(), +h: V.Ok(vs, ks)) -> V.Ok(Pa.Offer.values(k, bs, q, vs, i), ks):
  match vs h:
    case Fl.Val.con{+x, +rest} +h:
      K.and.i(H.Val.has(Bool.pick(Fl.Val, Pa.Place.needs(k, bs, q, i), x, Fl.Val.opq{}), ks), H.Val.has(Pa.Offer.values(k, bs, q, rest, 1n+i), ks),
        pick.in(Pa.Place.needs(k, bs, q, i), x, ks, K.and.l(H.Val.has(x, ks), H.Val.has(rest, ks), h)),
        values.in(rest, k, bs, q, 1n+i, ks, K.and.r(H.Val.has(x, ks), H.Val.has(rest, ks), h)))
    case Fl.Val.lab{_} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.ctor{_, _} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}
    case Fl.Val.fun{_, _} _:
      {==}
    case Fl.Val.exp{_, _} _:
      {==}
    case Fl.Val.nil{} _:
      {==}

def Offer.has(m: Maybe<&2, Pa.Offer>, +ks: H.Ks()) -> Bool:
  match m:
    case Some{Pa.Offer{_, vs, _}}:
      H.Val.has(vs, ks)
    case None{}:
      True{}

def offer.if(b: Maybe<&2, Nc.Beside>, +t: Pa.Offer, +ks: H.Ks(), h: R.True(Offer.has(Some{t}, ks))) -> R.True(Offer.has(Pa.Offer.if(b, t), ks)):
  match b:
    case Some{_}:
      h
    case None{}:
      {==}

# FACT
def offers(+k: Nat, +bs: List<&2, Fl.Block>, q: Pa.Place, +ks: H.Ks(), +h: R.True(Place.has(Some{q}, ks))) -> R.True(Offer.has(Pa.Place.offer(k, bs, q), ks)):
  match q h:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs} +h:
      offer.if(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}), Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}), ks,
        values.in(vs, k, bs, Pa.Place{Fl.Frame{f, vs}, hs}, 1n, ks, h))
