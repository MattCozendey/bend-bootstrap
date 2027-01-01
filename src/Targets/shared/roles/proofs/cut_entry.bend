# The entries of the table of the cuts of a main
# ==============================================
#
# FACT entry: when the table of a main says that the frame function f has a cut with this mask (Cuts.at of steps.bend), then the code of f has a cut with
# all holes of the offer of the mask. This is the last part of Held.fine (state.bend). long: the values of the frame are as many as its block takes.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../cut.bend as Cu
import ./cut_holes.bend as Ch
import ./cut_offer.bend as O
import ./cut_real.bend as Cr
import ./role_fine.bend as Rf
import ./state.bend as St
import ./steps.bend as Sp

def Cuts() -> Data:
  List<&2, Cu.Cut>

# x is a cut of f with this mask
def Is(x: Cu.Cut, +f: Nt.Fn, +mask: U32) -> Data:
  match x:
    case Cu.Cut{h, _, m, _}:
      Gc.And({h == f : Nt.Fn}, {m == mask : U32})

def In(+cs: Cuts(), +f: Nt.Fn, +mask: U32) -> Data:
  A.Ex(Cu.Cut, x => K.P2(Cr.Is.in(cs, x), Is(x, f, mask)))

def up(+y: Cu.Cut, +rest: Cuts(), +f: Nt.Fn, +mask: U32, h: In(rest, f, mask)) -> In(Con{y, rest}, f, mask):
  (+x, (a, b)) = h
  (x, (Inr{a}, b))

def at.in(cs: Cuts(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +mask: U32, h: Sp.Cuts.at(cs, f, g, k, mask)) -> In(cs, f, mask):
  match cs h:
    case Nil{} h:
      Empty.absurd(In(Nil{}, f, mask), h)
    case Con{Cu.Cut{+u, +n, +m, Fl.Block{+v, +w, +l, +c}}, +rest} Inl{Tuple{Tuple{a, _}, Tuple{_, b}}}:
      (Cu.Cut{u, n, m, Fl.Block{v, w, l, c}}, (Inl{{==}}, (a, b)))
    case Con{Cu.Cut{+u, +n, +m, Fl.Block{+v, +w, +l, +c}}, +rest} Inr{h}:
      up(Cu.Cut{u, n, m, Fl.Block{v, w, l, c}}, rest, f, mask, at.in(rest, f, g, k, mask, h))

def of(+q: Fs.Prog, +ok: Ch.T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +mask: U32, +vs: Fl.Val, h: In(Cr.Prog.cuts(q), f, mask), +long: {Ch.Arity(Fl.Block.find(Fs.Prog.blocks(q), f)) == 1n+Fl.Val.length(vs) : Nat}) -> Ch.Of(Fs.Prog.blocks(q), f, vs, mask):
  match h:
    case Tuple{Cu.Cut{+u, +n, +m, +b}, Tuple{+i, Tuple{+a, +e}}}:
      %e : Ch.Of(Fs.Prog.blocks(q), f, vs, _)
      %a : Ch.Of(Fs.Prog.blocks(q), _, vs, m)
      Ch.table(q, ok, u, n, m, b, vs, i, (%Equal.sym(Nt.Fn, u, f, a) : {Ch.Arity(Fl.Block.find(Fs.Prog.blocks(q), _)) == 1n+Fl.Val.length(vs) : Nat}; long))

# FACT
def entry(q: Fs.Prog, +ok: Ch.T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +g: Nt.Fn, +mask: U32, +vs: Fl.Val, +h: Sp.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, Fl.Val.length(vs), mask), +long: {Ch.Arity(Fl.Block.find(Fs.Prog.blocks(q), f)) == 1n+Fl.Val.length(vs) : Nat}) ->
  {St.Block.is_cut(Fl.Block.find(Fs.Prog.blocks(q), f), 1n+Fl.Val.length(vs), St.Offer.holes(O.Row.offer(f, vs, mask))) == True{} : Bool}:
  match q:
    case Fs.Prog{+st, +ps}:
      of(Fs.Prog{st, ps}, ok, f, mask, vs, at.in(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, g, Fl.Val.length(vs), mask, h), long)
