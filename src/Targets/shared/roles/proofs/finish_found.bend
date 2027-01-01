# roles: the functions that a helper has for its message
# ======================================================
#
# Ws.Work.built says that all functions of Wo.Role.funs are in the program of a helper. Here are those that Fun.finish needs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../names.bend as Nm
import ../slots.bend as Sl
import ../codec.bend as Cd
import ../message.bend as Ms
import ../commands.bend as Cm
import ../collect.bend as Co
import ../block.bend as Bl
import ../worker.bend as Wk
import ./slots_run.bend as R
import ./message_fields.bend as Mf
import ./main_found.bend as Fo

def Fs() -> Data:
  List<&2, Nt.Fun>

def Cat(xs: Fs(), ys: Fs()) -> Fs():
  List.append(&2, Nt.Fun, xs, ys)

def Is(+gs: Fs(), +u: Nat, +f: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Some{f} : Maybe<&2, Nt.Fun>}

# y: the layout of the target
def Found(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Fs()) -> Data:
  Gc.And(Gc.And(Is(gs, Wk.Code.finish(b), Wk.Fun.finish(b, Sl.Layout.role(y))), Is(gs, Wk.Code.pack(b), Wk.Fun.pack(b))), Gc.And(Gc.And(Is(gs, Ms.Code.tell(Wk.Code.tell(b)), Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))),
    Gc.And(Is(gs, Ms.Code.size(Wk.Code.tell(b)), Ms.Fun.size(Wk.Code.tell(b))), Is(gs, Ms.Code.fields(Wk.Code.tell(b)), Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))))),
      Gc.And(Mf.Writes(Wk.Code.codec(b), gs), Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)), gs))))

def second(+xs: Fs(), +ys: Fs(), +gs: Fs(), h: Gc.Funs.in(Cat(xs, ys), gs)) -> Gc.Funs.in(ys, gs):
  K.p2.snd(Gc.Funs.in(xs, gs), Gc.Funs.in(ys, gs), Fo.funs.cut(xs, ys, gs, h))

def message(+b: Nat, +c: Nat, +gs: Fs(), +rest: Fs(), h: Gc.And(Gc.Funs.in(Ms.Message.funs(b, c), gs), Gc.Funs.in(rest, gs))) -> Gc.And(Gc.And(Is(gs, Ms.Code.tell(b), Ms.Fun.tell(b, c)), Gc.And(Is(gs, Ms.Code.size(b), Ms.Fun.size(b)), Is(gs, Ms.Code.fields(b), Ms.Fun.fields(b, c)))), Gc.Funs.in(rest, gs)):
  ((x, (y, (z, _))), r) = h
  ((x, (y, z)), r)

def codec(+b: Nat, +gs: Fs(), +rest: Fs(), h: Gc.And(Gc.Funs.in(Cd.Codec.funs(b), gs), Gc.Funs.in(rest, gs))) -> Gc.And(Mf.Writes(b, gs), Gc.Funs.in(rest, gs)):
  ((_, (w, _)), r) = h
  (w, r)

def ends(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Fs(), one: Gc.And(Is(gs, Wk.Code.finish(b), Wk.Fun.finish(b, Sl.Layout.role(y))), Is(gs, Wk.Code.pack(b), Wk.Fun.pack(b))), w: Mf.Writes(Wk.Code.codec(b), gs),
  h: Gc.And(Gc.And(Is(gs, Ms.Code.tell(Wk.Code.tell(b)), Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))), Gc.And(Is(gs, Ms.Code.size(Wk.Code.tell(b)), Ms.Fun.size(Wk.Code.tell(b))), Is(gs, Ms.Code.fields(Wk.Code.tell(b)), Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))))),
    Gc.Funs.in(Cat(Co.Collect.funs(Wk.Code.alloc(b), y), Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b))), gs))) -> Found(b, y, ns, gs):
  (m, h) = h
  (one, (m, (w, second(Co.Collect.funs(Wk.Code.alloc(b), y), Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)), gs, h))))

def after(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Fs(), +ws: Cm.Ways, +s: Sl.Slots, one: Gc.And(Is(gs, Wk.Code.finish(b), Wk.Fun.finish(b, Sl.Layout.role(y))), Is(gs, Wk.Code.pack(b), Wk.Fun.pack(b))),
  h: Gc.And(Mf.Writes(Wk.Code.codec(b), gs), Gc.Funs.in(Cat(Cm.Commands.funs(ws), Cat(Sl.Slots.funs(Wk.Code.slots(b), s), Cat(Ms.Message.funs(Wk.Code.tell(b), Wk.Code.codec(b)), Cat(Co.Collect.funs(Wk.Code.alloc(b), y), Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)))))), gs))) -> Found(b, y, ns, gs):
  (w, h) = h
  +bl = {Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)) : Fs()}
  +co = {Co.Collect.funs(Wk.Code.alloc(b), y) : Fs()}
  +ms = {Ms.Message.funs(Wk.Code.tell(b), Wk.Code.codec(b)) : Fs()}
  ends(b, y, ns, gs, one, w, message(Wk.Code.tell(b), Wk.Code.codec(b), gs, Cat(co, bl), Fo.funs.cut(ms, Cat(co, bl), gs, second(Sl.Slots.funs(Wk.Code.slots(b), s), Cat(ms, Cat(co, bl)), gs, second(Cm.Commands.funs(ws), Cat(Sl.Slots.funs(Wk.Code.slots(b), s), Cat(ms, Cat(co, bl))), gs, h)))))

# FACT: a helper has them
def found(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wk.Part>, +gs: Fs(), h: Gc.Funs.in(Wk.Role.funs(b, y, ns, ps), gs)) -> Found(b, y, ns, gs):
  (_, (_, (fi, (_, (_, (_, (pa, h))))))) = h
  +s = Sl.Slots.of(y)
  +ws = {Cm.Ways{Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), s} : Cm.Ways}
  +rest = {Cat(Cm.Commands.funs(ws), Cat(Sl.Slots.funs(Wk.Code.slots(b), s), Cat(Ms.Message.funs(Wk.Code.tell(b), Wk.Code.codec(b)), Cat(Co.Collect.funs(Wk.Code.alloc(b), y), Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)))))) : Fs()}
  after(b, y, ns, gs, ws, s, (fi, pa), codec(Wk.Code.codec(b), gs, rest, Fo.funs.cut(Cd.Codec.funs(Wk.Code.codec(b)), rest, gs, second(Wk.Funs.resume(Wk.Words.most(), b, 0n), Cat(Cd.Codec.funs(Wk.Code.codec(b)), rest), gs, h))))
