# recode: a step of both codes
# ============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./run.bend as Rn

def At(+c: Fl.Code, +e: Fl.Val, +F: Y.Frs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, F}}

# c2 goes as c, from these levels on
def Go(+p: Js.Twin, +c: Fl.Code, +c2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens()) -> Type:
  @+e: Fl.Val -> @+g: Fl.Val -> @+F: Y.Frs() -> @+i: Kn.Inv(ls, m, ks, e, g) -> Rn.Seg(p, At(c, e, F), At(c2, g, F))

def pick(b: Bool, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.pick(b, c, d, e, F), Fl.Step.pick(b, c2, d2, g, F)):
  match b:
    case True{}:
      ihc(e, g, F, i)
    case False{}:
      ihd(e, g, F, i)

def open(v: Fl.Val, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 2n, n), 2n+n, ks)) -> Rn.Seg(p, Fl.Step.open(v, c, e, F), Fl.Step.open(v, c2, g, F)):
  match v:
    case Fl.Val.con{+x, +y}:
      ihc(Kn.Snoc2(e, x, y), Kn.Snoc2(g, x, y), F, Kn.inv.two(x, y, ls, n, ks, e, g, i))
    case Fl.Val.lab{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.rfl{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.opq{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.tup{_, _, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.ctor{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.nat{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.u32{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.word{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.odd{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.fun{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.exp{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.nil{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def if(b: Bool, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.if(b, Fl.State{c, e, F}), Fl.Step.if(b, Fl.State{c2, g, F})):
  match b:
    case True{}:
      ihc(e, g, F, i)
    case False{}:
      Rn.seg.stuck(p)

def split.if(b: Bool, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +x: Fl.Val, +y: Fl.Val, ihc: Go(p, c, c2, Rc.Levels.more(ls, 2n, n), 2n+n, ks)) -> Rn.Seg(p, Fl.Step.if(b, Fl.State{c, Kn.Snoc2(e, x, y), F}), Fl.Step.if(b, Fl.State{c2, Kn.Snoc2(g, x, y), F})):
  match b:
    case True{}:
      ihc(Kn.Snoc2(e, x, y), Kn.Snoc2(g, x, y), F, Kn.inv.two(x, y, ls, n, ks, e, g, i))
    case False{}:
      Rn.seg.stuck(p)

def split(t: Maybe<&2, Fl.Two>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +q0: Bool, +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 2n, n), 2n+n, ks)) -> Rn.Seg(p, Fl.Step.split(q0, t, c, e, F), Fl.Step.split(q0, t, c2, g, F)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      split.if(Nt.Bool.is_eq(q0, Cd.Quan.is_dead(q)), p, ls, n, ks, e, g, F, i, c, c2, x, y, ihc)
    case None{}:
      Rn.seg.stuck(p)

def unpair(t: Maybe<&2, Fl.Two>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 3n, n), 3n+n, ks)) -> Rn.Seg(p, Fl.Step.unpair(t, c, e, F), Fl.Step.unpair(t, c2, g, F)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      ihc(Kn.Snoc3(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y), Kn.Snoc3(g, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y), F, Kn.inv.three(Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y, ls, n, ks, e, g, i))
    case None{}:
      Rn.seg.stuck(p)

def rfl(v: Fl.Val, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.rfl(v, Fl.State{c, e, F}), Fl.Step.rfl(v, Fl.State{c2, g, F})):
  match v:
    case Fl.Val.rfl{}:
      ihc(e, g, F, i)
    case Fl.Val.lab{_}:
      Rn.seg.stuck(p)
    case Fl.Val.opq{}:
      Rn.seg.stuck(p)
    case Fl.Val.tup{_, _, _}:
      Rn.seg.stuck(p)
    case Fl.Val.ctor{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.nat{_}:
      Rn.seg.stuck(p)
    case Fl.Val.u32{_}:
      Rn.seg.stuck(p)
    case Fl.Val.word{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.odd{_}:
      Rn.seg.stuck(p)
    case Fl.Val.fun{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.exp{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.nil{}:
      Rn.seg.stuck(p)
    case Fl.Val.con{_, _}:
      Rn.seg.stuck(p)

def mat(v: Fl.Val, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +k: List<&2, Word(8n)>, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.mat(v, k, c, d, e, F), Fl.Step.mat(v, k, c2, d2, g, F)):
  match v:
    case Fl.Val.lab{+j}:
      pick(Sd.Name.is_eq(j, k), p, ls, n, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)
    case Fl.Val.rfl{}:
      Rn.seg.stuck(p)
    case Fl.Val.opq{}:
      Rn.seg.stuck(p)
    case Fl.Val.tup{_, _, _}:
      Rn.seg.stuck(p)
    case Fl.Val.ctor{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.nat{_}:
      Rn.seg.stuck(p)
    case Fl.Val.u32{_}:
      Rn.seg.stuck(p)
    case Fl.Val.word{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.odd{_}:
      Rn.seg.stuck(p)
    case Fl.Val.fun{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.exp{_, _}:
      Rn.seg.stuck(p)
    case Fl.Val.nil{}:
      Rn.seg.stuck(p)
    case Fl.Val.con{_, _}:
      Rn.seg.stuck(p)

def bind(v: Maybe<&2, Fl.Val>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 1n, n), 1n+n, ks)) -> Rn.Seg(p, Fl.Step.bind(v, c, e, F), Fl.Step.bind(v, c2, g, F)):
  match v:
    case Some{+x}:
      ihc(Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, Kn.inv.one(x, ls, n, ks, e, g, i))
    case None{}:
      Rn.seg.stuck(p)

def more(v: Fl.Val, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.more(v, c, d, e, F), Fl.Step.more(v, c2, d2, g, F)):
  match v:
    case Fl.Val.con{_, _}:
      ihc(e, g, F, i)
    case Fl.Val.nil{}:
      ihd(e, g, F, i)
    case Fl.Val.lab{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.rfl{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.opq{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.tup{_, _, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.ctor{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.nat{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.u32{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.word{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.odd{_}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.fun{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})
    case Fl.Val.exp{_, _}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def found(v: Maybe<&2, Fl.Val>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 1n, n), 1n+n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.found(v, c, d, e, F), Fl.Step.found(v, c2, d2, g, F)):
  match v:
    case Some{+x}:
      ihc(Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, Kn.inv.one(x, ls, n, ks, e, g, i))
    case None{}:
      ihd(e, g, F, i)

def array(v: Maybe<&2, Maybe<&2, Fl.Val>>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, 1n, n), 1n+n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.array(v, c, d, e, F), Fl.Step.array(v, c2, d2, g, F)):
  match v:
    case Some{+x}:
      found(x, p, ls, n, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)
    case None{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def test(v: Maybe<&2, Bool>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.test(v, c, d, e, F), Fl.Step.test(v, c2, d2, g, F)):
  match v:
    case Some{+b}:
      pick(b, p, ls, n, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)
    case None{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def arm.hit(b: Bool, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +r: Nat, +vs: Fl.Val, +c: Fl.Code, +c2: Fl.Code, +o: Fl.Code, +o2: Fl.Code, q: {Nat.is_eq(r, Fl.Val.length(vs)) == b : Bool}, ihc: Go(p, c, c2, Rc.Levels.more(ls, r, n), Nat.add(r, n), ks), iho: Go(p, o, o2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.arm.hit(b, vs, c, o, e, F), Fl.Step.arm.hit(b, vs, c2, o2, g, F)):
  match b:
    case True{}:
      ihc(Fl.Val.append(e, vs), Fl.Val.append(g, vs), F, Kn.inv.app(r, vs, ls, n, ks, e, g, i, K.eq.nat(r, Fl.Val.length(vs), q)))
    case False{}:
      iho(e, g, F, i)

def arm.if(b: Bool, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +r: Nat, +vs: Fl.Val, +c: Fl.Code, +c2: Fl.Code, +o: Fl.Code, +o2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, r, n), Nat.add(r, n), ks), iho: Go(p, o, o2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.arm.if(b, r, vs, c, o, d, e, F), Fl.Step.arm.if(b, r, vs, c2, o2, d2, g, F)):
  match b:
    case True{}:
      arm.hit(Nat.is_eq(r, Fl.Val.length(vs)), p, ls, n, ks, e, g, F, i, r, vs, c, c2, o, o2, {==}, ihc, iho)
    case False{}:
      ihd(e, g, F, i)

def arm.of(v: Maybe<&2, Fl.View>, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +c2: Fl.Code, +o: Fl.Code, +o2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, r, n), Nat.add(r, n), ks), iho: Go(p, o, o2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.arm.of(v, k, r, c, o, d, e, F), Fl.Step.arm.of(v, k, r, c2, o2, d2, g, F)):
  match v:
    case Some{Fl.View{+j, +vs}}:
      arm.if(Sd.Name.is_eq(j, k), p, ls, n, ks, e, g, F, i, r, vs, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case None{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def arm(v: Fl.Val, +p: Js.Twin, +ls: Rc.Levels(), +n: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, n, ks, e, g), +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +c2: Fl.Code, +o: Fl.Code, +o2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, ihc: Go(p, c, c2, Rc.Levels.more(ls, r, n), Nat.add(r, n), ks), iho: Go(p, o, o2, ls, n, ks), ihd: Go(p, d, d2, ls, n, ks)) -> Rn.Seg(p, Fl.Step.arm(v, k, r, c, o, d, e, F), Fl.Step.arm(v, k, r, c2, o2, d2, g, F)):
  match v:
    case Fl.Val.odd{+j}:
      pick(Sd.Name.is_eq(j, k), p, ls, n, ks, e, g, F, i, o, o2, d, d2, iho, ihd)
    case Fl.Val.lab{+a1}:
      arm.of(Fl.Val.view(Fl.Val.lab{a1}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.rfl{}:
      arm.of(Fl.Val.view(Fl.Val.rfl{}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.opq{}:
      arm.of(Fl.Val.view(Fl.Val.opq{}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.tup{+a1, +a2, +a3}:
      arm.of(Fl.Val.view(Fl.Val.tup{a1, a2, a3}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.ctor{+a1, +a2}:
      arm.of(Fl.Val.view(Fl.Val.ctor{a1, a2}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.nat{+a1}:
      arm.of(Fl.Val.view(Fl.Val.nat{a1}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.u32{+a1}:
      arm.of(Fl.Val.view(Fl.Val.u32{a1}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.word{+a1, +a2}:
      arm.of(Fl.Val.view(Fl.Val.word{a1, a2}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.fun{+a1, +a2}:
      arm.of(Fl.Val.view(Fl.Val.fun{a1, a2}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.exp{+a1, +a2}:
      arm.of(Fl.Val.view(Fl.Val.exp{a1, a2}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.nil{}:
      arm.of(Fl.Val.view(Fl.Val.nil{}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)
    case Fl.Val.con{+a1, +a2}:
      arm.of(Fl.Val.view(Fl.Val.con{a1, a2}), p, ls, n, ks, e, g, F, i, k, r, c, c2, o, o2, d, d2, ihc, iho, ihd)

