# X2: the host between two turns, for each status
# ===============================================
#
# host: X.Host.law of lanes_x2.bend in the place boots, from Boots.host.law and Module.law of lanes_x2_laws.bend. w: the place before, which only counts here

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ./lanes_x2_ends.bend as En
import ./lanes_x2_host.bend as Ho
import ./lanes_x2_talk.bend as Tk

# 0: it goes on
def zero(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +o: Br.Says, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), h: L.Boots.keeps(Br.Host.does(0n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(0, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  Tk.goes(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, h)

# 4: more pages, or not
def four.of(m: Maybe<&2, Mm.Buffers>, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +o: Br.Says, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), h: L.Boots.keeps(Br.Host.on(m, o, xs, Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) ->
  X.Hosted(z, w, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, x => Sv.Spirv.dispatch(X.Fixed.host(z), x, order, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs), m))):
  match m:
    case Some{+v}:
      Tk.goes(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, w, el, order, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), v, Ho.rest(X.Run.free(X.Fixed.run(z)), gs, gr), fine, fw, wh, cn, h)
    case None{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.bad()), h)

def four(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +o: Br.Says, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), h: L.Boots.keeps(Br.Host.does(4n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(4, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  four.of(Sv.Spirv.grow(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), Sv.Spirv.answer(gs), X.Fixed.most(z)), module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, o, wh, cn, h)

# 3: the request a of the turn that ended
def three(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +a: T.Bytes(), +f: Fl.Val, +wh: X.Says.where(Br.Says.gives{Fs.Turn.ask{a, f}}, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{Br.Says.gives{Fs.Turn.ask{a, f}}, i}, z, s, xs), +sa: {Br.Host.said(ds) == Some{a} : Maybe<&2, T.Bytes()>},
  h: L.Boots.keeps(Br.Host.does(3n, ds, Br.Says.gives{Fs.Turn.ask{a, f}}, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match wh:
    case Tuple{+en, Tuple{+es, Tuple{+ex, +eq}}}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Sv.Spirv.said(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4)), Some{a}, sa) : X.Hosted(z, w, Sv.Spirv.or_bad(Maybe.map(&2, T.Bytes(), Sv.Spirv.Next, q => Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, xs, Con{q, qs}), _)))
      Tk.goes(module, z, t, n, us, asked, k, j, s, xs, Con{a, qs}, odd, e, w0, Br.Says.wants{}, i, left, w, el, order, ts, gs, ds, gr, fine, fw, Inr{Tuple{a, Tuple{f, Tuple{qs, Tuple{en, Tuple{es, Tuple{ex, Tuple{{==}, eq}}}}}}}},
        Tk.counts.asked(left, z, s, X.Start(k, j), xs, a, f, i, (%Equal.sym(X.Bs(), xs, us, ex) : {s == Br.Start.next(Fs.Turn.ask{a, f}, _, X.Start(k, j)) : Fl.Step}; es), cn), h)

# 2: the result
def two(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +w: X.Pos, +fine: X.Fixed.fine(z), +a: T.Bytes(), +wh: X.Says.where(Br.Says.gives{Fs.Turn.halt{a}}, z, t, n, us, asked, k, j, s, xs, qs), +sa: {Br.Host.said(ds) == Some{a} : Maybe<&2, T.Bytes()>}) -> X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match wh:
    case Tuple{+en, Tuple{_, Tuple{_, +eq}}}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Sv.Spirv.said(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4)), Some{a}, sa) : X.Hosted(z, w, Sv.Spirv.or_bad(Maybe.map(&2, T.Bytes(), Sv.Spirv.Next, y => Sv.Spirv.Next.end{Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), y}}, _)))
      Inl{Tuple{Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), a}, Tuple{{==}, En.halt(z, t, n, us, asked, k, j, qs, a, fine, en, eq)}}}

# 6: no result
def six(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +w: X.Pos, +fine: X.Fixed.fine(z), +wh: X.Says.where(Br.Says.gives{Fs.Turn.none{}}, z, t, n, us, asked, k, j, s, xs, qs)) -> X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match wh:
    case Tuple{+en, _}:
      Inl{Tuple{Oc.Outcome.no_result{}, Tuple{{==}, En.none(z, t, n, us, asked, k, j, fine, en)}}}

# 1: the program asks for the next input
# --------------------------------------

def Bs.none(xs: X.Bs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.not(+x: T.Bytes(), +xs: X.Bs(), +e: {Nil{} == Con{x, xs} : X.Bs()}) -> Empty:
  K.ft(Empty, Equal.cong(X.Bs(), Bool, y => Bs.none(y), Nil{}, Con{x, xs}, e))

def next.nil(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +qs: X.Bs(), +w: X.Pos, +fine: X.Fixed.fine(z), +wh: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Nil{}, qs)) -> X.Hosted(z, w, Sv.Spirv.Next.end{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), qs)}}):
  match wh:
    case Inl{Tuple{+ex, _}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.Next.end{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), qs)}}), nil.not(X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), ex))
    case Inr{Tuple{+a, Tuple{+f, Tuple{+ps, Tuple{+en, Tuple{_, Tuple{+ex, Tuple{+eq, +ep}}}}}}}}:
      %Equal.sym(X.Bs(), qs, Con{a, ps}, eq) : X.Hosted(z, w, Sv.Spirv.Next.end{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), _)}})
      Inl{Tuple{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{a, ps})}, Tuple{{==}, En.yield(z, t, n, asked, k, j, ps, a, f, fine, (%Equal.sym(X.Bs(), Nil{}, us, ex) : X.Ended(z, t, n, _, asked, k, j, Fs.Turn.ask{a, f}); en), ep)}}}

# short: the input x has more bytes than the program has room for, and it asks for it again
def taken(short: Bool, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +x: T.Bytes(), +xs: X.Bs(), +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +v: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Con{x, xs}, qs),
  +cn: X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, Con{x, xs}), h: L.Boots.keeps(Br.Served.on{Bool.pick(Br.Says, short, Br.Says.wants{}, Br.Says.has{}), Bool.pick(X.Bs(), short, Con{x, xs}, xs), On.Fresh(v, Sv.Spirv.turn(ts))}, z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) ->
  X.Hosted(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), v, order, ts, gs, Bool.pick(X.Bs(), short, Con{x, xs}, xs), qs)):
  match short:
    case True{}:
      Tk.goes(module, z, t, n, us, asked, k, j, s, Con{x, xs}, qs, odd, e, w0, Br.Says.wants{}, i, left, w, el, order, ts, gs, v, gr, fine, fw, wh, cn, h)
    case False{}:
      Tk.begun(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, v, gr, fine, fw, Tk.counts.taken(left, z, s, x, xs, i, cn), Tk.begins(z, t, n, us, asked, k, j, s, x, xs, qs, wh), h)

def put.of(m: Maybe<&2, Mm.Buffers>, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +x: T.Bytes(), +xs: X.Bs(), +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +r: U32, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Con{x, xs}, qs),
  +cn: X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, Con{x, xs}), h: L.Boots.keeps(Br.Host.on(m, Br.Wants(x, r), Br.Inputs(x, r, xs), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) ->
  X.Hosted(z, w, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, y => Sv.Spirv.dispatch(X.Fixed.host(z), y, order, ts, gs, Bool.pick(X.Bs(), Sv.Spirv.is_short(x, r), Con{x, xs}, xs), qs), m))):
  match m:
    case Some{+v}:
      taken(Sv.Spirv.is_short(x, r), module, z, t, n, us, asked, k, j, s, qs, odd, e, w0, x, xs, i, left, w, el, order, ts, gs, v, gr, fine, fw, wh, cn, h)
    case None{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.bad()), h)

def fits.of(ok: Bool, fl: L.Fit.law(), module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +x: T.Bytes(), +xs: X.Bs(), +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Con{x, xs}, qs),
  +cn: X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, Con{x, xs}), +eo: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == ok : Bool},
  h: L.Boots.keeps(Bool.pick(Br.Served.to, ok, Br.Host.on(Sv.Spirv.put(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), x), Br.Wants(x, Sv.Spirv.control(ds, 4)), Br.Inputs(x, Sv.Spirv.control(ds, 4), xs), Sv.Spirv.turn(ts)), Br.Served.end{}), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) ->
  X.Hosted(z, w, Sv.Spirv.input.if(ok, x, xs, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, qs)):
  match ok:
    case True{}:
      put.of(Sv.Spirv.put(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), x), module, z, t, n, us, asked, k, j, s, qs, odd, e, w0, x, xs, i, left, w, el, order, ts, gs, Sv.Spirv.control(ds, 4), gr, fine, fw, wh, cn, h)
    case False{}:
      Ho.out(z, w, Tk.fit.not(fl, z, s, x, xs, qs, fine, Tk.input(z, t, n, us, asked, k, j, s, x, xs, qs, wh), eo))

def one(xs: X.Bs(), fl: L.Fit.law(), module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, xs), h: L.Boots.keeps(Br.Host.does(1n, ds, Br.Says.wants{}, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match xs:
    case Nil{}:
      next.nil(z, t, n, us, asked, k, j, s, qs, w, fine, wh)
    case Con{+x, +rest}:
      fits.of(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), fl, module, z, t, n, us, asked, k, j, s, qs, odd, e, w0, x, rest, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, {==}, h)

# All of them
# -----------

def Fits(+q: Nat, +o: Br.Says, +z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers) -> Data:
  Br.Host.fits(q, o, X.Fixed.driver(z), X.Fixed.g(z), s, Br.Host.said(ds))

def by.one(o: Br.Says, fl: L.Fit.law(), module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +fg: Fits(1n, o, z, s, ds), h: L.Boots.keeps(Br.Host.does(1n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match o:
    case Br.Says.gives{Fs.Turn.halt{+a}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.ask{+a, +f}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.none{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.wrong{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.more{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.wants{}:
      one(xs, fl, module, z, t, n, us, asked, k, j, s, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, h)
    case Br.Says.has{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(1, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)

def by.two(o: Br.Says, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +fg: Fits(2n, o, z, s, ds), h: L.Boots.keeps(Br.Host.does(2n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match o:
    case Br.Says.gives{Fs.Turn.halt{+a}}:
      two(z, t, n, us, asked, k, j, s, xs, qs, order, ts, gs, ds, w, fine, a, wh, fg)
    case Br.Says.gives{Fs.Turn.ask{+a, +f}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.none{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.wrong{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.more{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.wants{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.has{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(2, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)

def by.three(o: Br.Says, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +fg: Fits(3n, o, z, s, ds), h: L.Boots.keeps(Br.Host.does(3n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match o:
    case Br.Says.gives{Fs.Turn.halt{+a}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.ask{+a, +f}}:
      three(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, a, f, wh, cn, fg, h)
    case Br.Says.gives{Fs.Turn.none{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.wrong{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.more{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.wants{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.has{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(3, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)

# the turn gets stuck after its input, so it ended without a value
def stuck.ends(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), wh: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), h: Br.Stuck(X.Fixed.g(z), s)) -> X.Ended(z, t, n, us, asked, k, j, Fs.Turn.none{}):
  match wh h:
    case Tuple{+at, Tuple{+es, _}} Tuple{+m, +e}:
      Tuple{at, Tuple{m, (%es : {Fs.Step.turn(Fl.State.run(m, X.Fixed.blocks(z), _)) == Fs.Turn.none{} : Fs.Turn}; (%Equal.sym(Fl.Step, Fl.State.run(m, X.Fixed.blocks(z), s), Fl.Step.stuck{}, e) : {Fs.Step.turn(_) == Fs.Turn.none{} : Fs.Turn}; {==}))}}

def by.six(o: Br.Says, module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +fg: Fits(6n, o, z, s, ds), h: L.Boots.keeps(Br.Host.does(6n, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match o:
    case Br.Says.gives{Fs.Turn.halt{+a}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.ask{+a, +f}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.none{}}:
      six(z, t, n, us, asked, k, j, s, xs, qs, order, ts, gs, ds, w, fine, wh)
    case Br.Says.gives{Fs.Turn.wrong{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.gives{Fs.Turn.more{}}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.wants{}:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(6, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), fg)
    case Br.Says.has{}:
      Inl{Tuple{Oc.Outcome.no_result{}, Tuple{{==}, En.none(z, t, n, us, asked, k, j, fine, stuck.ends(z, t, n, us, asked, k, j, s, xs, qs, wh, fg))}}}

def five(o: Br.Says, +z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers, fg: Fits(5n, o, z, s, ds)) -> {X.Run.free(X.Fixed.run(z)) == False{} : Bool}:
  match o:
    case Br.Says.gives{Fs.Turn.halt{_}}:
      fg
    case Br.Says.gives{Fs.Turn.ask{_, _}}:
      fg
    case Br.Says.gives{Fs.Turn.none{}}:
      fg
    case Br.Says.gives{Fs.Turn.wrong{}}:
      fg
    case Br.Says.gives{Fs.Turn.more{}}:
      fg
    case Br.Says.wants{}:
      fg
    case Br.Says.has{}:
      fg

def by(q: Nat, fl: L.Fit.law(), module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +o: Br.Says, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +fg: Fits(q, o, z, s, ds), h: L.Boots.keeps(Br.Host.does(q, ds, o, xs, Sv.Spirv.answer(gs), X.Fixed.most(z), Sv.Spirv.turn(ts)), z, X.Turn.of(z, s, X.Bank(odd), e, w0), i)) -> X.Hosted(z, w, Sv.Spirv.serve(U32.from_nat(q), X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)):
  match q:
    case 0n:
      zero(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, o, wh, cn, h)
    case 1n:
      by.one(o, fl, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, fg, h)
    case 2n:
      by.two(o, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, fg, h)
    case 3n:
      by.three(o, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, fg, h)
    case 4n:
      four(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, o, wh, cn, h)
    case 5n:
      Ho.out(z, w, five(o, z, s, ds, fg))
    case 6n:
      by.six(o, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, el, order, ts, gs, ds, gr, fine, fw, wh, cn, fg, h)
    case 7n++m0:
      Empty.absurd(X.Hosted(z, w, Sv.Spirv.serve(U32.from_nat(7n+m0), X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)), h)

def rule.use(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, g: L.Boots.host.goes(z, s, r, e, w, k, o, xs, x, n, bs), +fine: X.Fixed.fine(z), +gv: Br.Driver.gives(X.Fixed.driver(z), x),
  bo: Br.Boots(False{}, k, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, Mm.Buffers.settle(bs)), +kp: L.Kept(z, Mm.Buffers.settle(bs))) -> L.Boots.host.after(Br.Status(bs), z, s, r, e, w, k, o, xs, x, n, bs):
  g(fine)(gv)(bo)(kp)

def done(fl: L.Fit.law(), module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +o: Br.Says, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), h: L.Boots.host.after(Br.Status(ds), z, s, X.Bank(odd), e, w0, i, o, xs, Sv.Spirv.answer(gs), Sv.Spirv.turn(ts), ds)) ->
  X.Hosted(z, Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), X.Serves(z, Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), order, ts, gs, ds)):
  match h:
    case Tuple{+fg, kp}:
      +w = {Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left) : X.Pos}
      %Tk.status(Sv.Spirv.control(ds, 0), Br.Status(ds), {==}) : X.Hosted(z, w, Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs))
      by(Br.Status(ds), fl, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, w, {==}, order, ts, gs, ds, gr, fine, fw, o, wh, cn, fg, kp)

# LAW: Host.law in this place
def host(fl: L.Fit.law(), module: L.Module.law(), rule: L.Boots.host.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), h: X.Held(False{}, z, Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), Mm.Buffers.settle(ds))) ->
  X.Hosted(z, Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), X.Serves(z, Tk.Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), order, ts, gs, ds)):
  match h:
    case Tuple{Tuple{bo, +sz}, Tuple{+wh, Tuple{+fine, Tuple{Tuple{+fw, +ct}, +cn}}}}:
      +tw = {Se.twice(ds) : {Mm.Buffers.settle(Mm.Buffers.settle(ds)) == Mm.Buffers.settle(ds) : Mm.Buffers}}
      done(fl, module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, i, left, order, ts, gs, ds, gr, fine, fw, o, wh, cn,
        rule.use(z, s, X.Bank(odd), e, w0, i, o, xs, Sv.Spirv.answer(gs), Sv.Spirv.turn(ts), ds, rule(z)(s)(X.Bank(odd))(e)(w0)(i)(o)(xs)(Sv.Spirv.answer(gs))(Sv.Spirv.turn(ts))(ds), fine, Ho.gives(z, gs, gr), bo, Tuple{(%tw : X.Sized(z, _); sz), (%tw : S.Control.is(_, 1, 1); ct)}))
