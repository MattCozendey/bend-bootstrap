# A frame that has a cut is a place
# =================================
#
# The cuts come from the homes of the program (../cut.bend), so no frame of the runtime has one. With push_place.bend
# this gives the path that Held.fine asks for (state.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./call_spec.bend as C
import ./joined_call.bend as J
import ./push_place.bend as Pu
import ./state.bend as Sa

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Cuts() -> Data:
  List<&2, Cu.Cut>

# each cut is of a function of a def
def All.own(cs: Cuts()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Cu.Cut{+f, _, _, _}, rest}:
      K.P2(T(Pu.Fn.is_own(f)), All.own(rest))

def May.own(c: Maybe<&2, Cu.Cut>) -> Data:
  match c:
    case Some{Cu.Cut{+f, _, _, _}}:
      T(Pu.Fn.is_own(f))
    case None{}:
      Unit

def all.app(as: Cuts(), +bs: Cuts(), h: All.own(as), g: All.own(bs)) -> All.own(List.append(&2, Cu.Cut, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{Cu.Cut{+f, +n, +m, +b}, +rest}:
      (a, r) = h
      (a, all.app(rest, bs, r, g))

def all.add(c: Maybe<&2, Cu.Cut>, +u: Nat, -more: Nat -> Cuts(), h: May.own(c), go: @+v: Nat -> All.own(more(v))) -> All.own(Cu.Cuts.add(c, u, more)):
  match c:
    case Some{Cu.Cut{+f, +n, +m, +b}}:
      (h, go(1n+u))
    case None{}:
      go(u)

def when.own(cut: Maybe<&2, Fl.Code>, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, h: T(Pu.Fn.is_own(f))) -> May.own(Cu.Cut.when(cut, f, n, c, g, e)):
  match cut:
    case Some{+d}:
      h
    case None{}:
      Unit{}

def of.own(few: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, h: T(Pu.Fn.is_own(f))) -> May.own(Cu.Cut.of(few, f, n, c, g, e)):
  match few:
    case True{}:
      when.own(Cu.Code.cut(c, n, [0n], e), f, n, c, g, e, h)
    case False{}:
      Unit{}

def block.own(w: Fl.Way, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, h: T(Pu.Fn.is_own(f))) -> May.own(Cu.Block.cut(Fl.Block{f, w, n, c}, g, e)):
  match w:
    case Fl.Way.frame{}:
      of.own(Nat.is_le(n, 31n), f, n, c, g, e, h)
    case Fl.Way.run{}:
      Unit{}
    case Fl.Way.exp{}:
      Unit{}
    case Fl.Way.fun{_}:
      Unit{}

def home.own(h: Nt.Home, +f: Nt.Fn, +z: Nat, no: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), e: T(Nt.Fn.is_eq(f, Nt.Home.fn(h, z)))) -> T(Pu.Fn.is_own(f)):
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Nt.Fn, f, Nt.Fn.def{s, k, z}, Sam.fn.eq(f, Nt.Fn.def{s, k, z}, e)) : T(Pu.Fn.is_own(_))
      {==}
    case Nt.Home.rt{}:
      K.ff(T(Pu.Fn.is_own(f)), no)

def blocks.own(bs: List<&2, Fl.Block>, +h: Nt.Home, +z: Nat, +u: Nat, +e: Cu.End, +no: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +w: T(Fs.Blocks.are_of(bs, h, z))) -> All.own(Cu.Blocks.cuts(bs, u, e)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +y, +n, +c}, +rest}:
      all.add(Cu.Block.cut(Fl.Block{f, y, n, c}, Nt.Home.fn(Cu.Home.cuts(), u), e), u, v => Cu.Blocks.cuts(rest, v, e),
        block.own(y, f, n, c, Nt.Home.fn(Cu.Home.cuts(), u), e, home.own(h, f, z, no, K.and.l(Nt.Fn.is_eq(f, Nt.Home.fn(h, z)), Fs.Blocks.are_of(rest, h, 1n+z), w))),
        +v => blocks.own(rest, h, 1n+z, v, e, no, K.and.r(Nt.Fn.is_eq(f, Nt.Home.fn(h, z)), Fs.Blocks.are_of(rest, h, 1n+z), w)))

def parts.own(ps: List<&2, Fs.Part>, +u: Nat, +e: Cu.End, +n: T(Fs.Parts.are_named(ps))) -> All.own(Cu.Parts.cuts(ps, u, e)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, e)
      all.app(cs, Cu.Parts.cuts(rest, Nat.add(List.length(&2, Cu.Cut, cs), u), e),
        blocks.own(bs, h, 0n, u, e, K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), Jb.named.two(h, bs, rest, n)), Jb.named.of(h, bs, rest, n)),
        parts.own(rest, Nat.add(List.length(&2, Cu.Cut, cs), u), e, Jb.named.rest(h, bs, rest, n)))

def has.own(cs: Cuts(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, a: All.own(cs), h: C.Cuts.has(cs, f, g, k)) -> T(Pu.Fn.is_own(f)):
  match cs:
    case Nil{}:
      Empty.absurd(T(Pu.Fn.is_own(f)), h)
    case Con{Cu.Cut{+y, +n, +m, Fl.Block{+u, +w, +i, +c}}, +rest}:
      (o, r) = a
      match h:
        case Inl{Tuple{e, _}}:
          %e : T(Pu.Fn.is_own(_))
          o
        case Inr{i2}:
          has.own(rest, f, g, k, r, i2)

# LAW: the source program comes from s to the call d, and a frame with a cut waits for d. Then this frame is a place
def a_cut_is_a_place(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +y: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: Cu.End, +p: Sa.Place, +s: Fl.Step, +d: Ss.Call, +u: Nt.Fn, +vs: Fl.Val, +g: Nt.Fn,
  +c: C.Cuts.has(Cu.Parts.cuts(ps, 0n, e), u, g, Fl.Val.length(vs)), +at: Sa.Run.at(Ro.Run{Fs.Prog{st, ps}, y, i, rs}, p, s), +t: J.To(Fs.Prog.blocks(Fs.Prog{st, ps}), s, d), +h: Pu.In(Fl.Frame{u, vs}, L.Call.frames(d))) ->
  Pu.Is.place(Ro.Run{Fs.Prog{st, ps}, y, i, rs}, Fl.Frame{u, vs}):
  Pu.a_frame_of_a_call_is_a_place(Ro.Run{Fs.Prog{st, ps}, y, i, rs}, p, s, d, Fl.Frame{u, vs},
    has.own(Cu.Parts.cuts(ps, 0n, e), u, g, Fl.Val.length(vs), parts.own(ps, 0n, e, Jb.ok.parts(st, ps, Fs.Prog.blocks(Fs.Prog{st, ps}), ok)), c), at, t, h)
