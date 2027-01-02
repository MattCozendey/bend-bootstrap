# Link: each operation
# ====================
#
# What the code of an operation leaves, for operands of its shapes (./ops_prims.bend, Arm).

import Base
import ../../../../Book/impl.bend as Bk
import ./compare.bend as Cm
import ../../Emit/impl.bend as Em
import ../../shared/proofs/frag.bend as Fg
import ../../shared/proofs/fixed.bend as Fx
import ./good.bend as Go
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../Native/impl.bend as Nt
import ./nums.bend as Nu
import ./look.bend as Lk
import ./sim_op.bend as Op
import ./ops_tag.bend as Ot
import ./place.bend as Pc
import ./rel.bend as Re
import ./rels.bend as Rl
import ../../../../Shared/shared.bend as Sd
import ./tag.bend as Tg
import ./sim_op2.bend as Tw
import ../../../../Shared/proofs/u32.bend as U321
import ./sim_op3.bend as Wo
import ./ops_adr.bend as Oa
import ./ops_arr.bend as Oy
import ./ops_word.bend as Wd
import ./ops_u.bend as Ow
import ./ops_prims.bend as Bt
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/half.bend as Hal
import ../../../../Shared/proofs/num.bend as Num
import ../../../../Shared/proofs/sums.bend as Sum
import ../../shared/proofs/code.bend as Cod
import ../../../../Wasm/shared/shared/syntax.bend as Syn
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Num2
import ../../../../Shared/proofs/divide.bend as Div
import ../../../../Shared/proofs/logic.bend as Log
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/lin.bend as Lin

def held(-n: Nu.Nums, -w: Nt.Wd, o: Re.Ok(n, w)) -> {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  K.p2.fst({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w), o)

def sound(-n: Nu.Nums, -w: Nt.Wd, o: Re.Ok(n, w)) -> Re.Sound(n, w):
  K.p2.snd({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w), o)

def when(b: Bool, +v: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op,
  k: @+g: K.Yes(b) -> @+f: {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), su, h, l, ps, v, st)) -> Bt.Done(p, ps, su, st, h, l, o, Nt.Op.fit(b, v)):
  match b:
    case True{}: k({==})
    case False{}: _ => Unit{}

def label(w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), w, hx, lx)) -> Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.label{}, Maybe.map(&2, List<&2, Word(8n)>, Nt.Wd, k => Nt.Wd.lab{k}, Nt.Wd.name(w))):
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, False{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.label{}, Some{Nt.Wd.lab{k}}), rx, +ox => f => Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a)}, st}, h, l, ps, st, Nt.Wd.lab{k}, 656, Nu.Lab(Pc.Pl.n(p), k), (f, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n))), sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, ox))), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a), Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, Em.Wd.ptr.flags(d, c), m, Tg.owned.seven(False{}, d, c, K.p2.snd(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n))), sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, ox))))), st, h, l, r)))
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, True{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.label{}, Some{Nt.Wd.lab{k}}), rx, +ox => f => Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a)}, st}, h, l, ps, st, Nt.Wd.lab{k}, 656, Nu.Lab(Pc.Pl.n(p), k), (f, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n))), sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}, ox))), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), m, Tg.owned.seven(True{}, d, c, K.p2.snd(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2(K.Yes(Nat.is_lt(0n, c)), K.Yes(Nat.is_lt(c, 16n))), sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}, ox))))), st, h, l, r)))
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}: _ => Unit{}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: _ => Unit{}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: _ => Unit{}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: _ => Unit{}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: _ => Unit{}
    case Nt.Wd.ctor{+k}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ctor{k}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.label{}, Some{Nt.Wd.lab{k}}), rx, ox => f => Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}, st}, h, l, ps, st, Nt.Wd.lab{k}, 656, Nu.Lab(Pc.Pl.n(p), k), (f, sound(Pc.Pl.n(p), Nt.Wd.ctor{k}, ox)), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0, Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, 16, m, {==}), st, h, l, r)))
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{_, _}: _ => Unit{}
    case Nt.Wd.fwd{_}: _ => Unit{}
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def adr(w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), w, hx, lx)) -> Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Maybe.map(&2, Nat, Nt.Wd, a => Nt.Wd.adr{a}, Nt.Wd.at(w))):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, False{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Some{Nt.Wd.adr{a}}), rx, ox => f => ((f, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Op.Al(a), Ot.cell.lo(t, d, a, False{}, Pc.Pl.n(p))) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st); Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, False{}}, Nt.Wd.ptr{t, d, a, False{}}, held(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}, ox))), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}})}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st))))
    case Nt.Wd.ptr{+t, +d, +a, True{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Some{Nt.Wd.adr{a}}), rx, ox => f => ((f, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Op.Al(a), Ot.cell.lo(t, d, a, True{}, Pc.Pl.n(p))) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st); Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, True{}}, Nt.Wd.ptr{t, d, a, True{}}, held(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}, ox))), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}})}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st))))
    case Nt.Wd.ctor{_}: _ => Unit{}
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{_, _}: _ => Unit{}
    case Nt.Wd.fwd{+a}: Bt.whole(Pc.Pl.n(p), Nt.Wd.fwd{a}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Some{Nt.Wd.adr{a}}), rx, ox => f => ((f, Unit{}), Tw.adr(p, ps, 1664, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, held(Pc.Pl.n(p), Nt.Wd.fwd{a}, ox))), st, h, l, r)))
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{+a, +i, +j, False{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, False{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Some{Nt.Wd.adr{a}}), rx, ox => f => ((f, Unit{}), Tw.adr(p, ps, Em.Hi(Em.Flat.kind(i, j), Em.Flag.data()), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, False{}}, Nt.Wd.arr{a, i, j, False{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, False{}}, ox)))), st, h, l, r)))
    case Nt.Wd.arr{+a, +i, +j, True{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, True{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.adr{}, Some{Nt.Wd.adr{a}}), rx, ox => f => ((f, Unit{}), Tw.adr(p, ps, Em.Hi(Em.Flat.kind(i, j), Tg.Owned(True{}, Em.Flag.data())), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, True{}}, Nt.Wd.arr{a, i, j, True{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, True{}}, ox)))), st, h, l, r)))
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def move(w: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), w, hx, lx), +oy: Re.Ok(Pc.Pl.n(p), Nt.Wd.adr{a})) -> Bt.Done(p, ps, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, st, h, l, Nt.Op.move{}, Nt.Wd.move(w, a)):
  match w:
    case Nt.Wd.ptr{+t, +d, +b, False{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, st, h, l, Nt.Op.move{}, Some{Nt.Wd.ptr{t, d, a, False{}}}), rx, ox => +f => Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), 0}, st}}, h, l, ps, st, Nt.Wd.ptr{t, d, a, False{}}, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), Op.Al(a), (f, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}, ox)), Ot.cell.move(t, d, b, False{}, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Op.Al(a), Ot.cell.lo(t, d, a, False{}, Pc.Pl.n(p))), Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, False{}}, Nt.Wd.ptr{t, d, a, False{}}, f)), st, h, l, r)))
    case Nt.Wd.ptr{+t, +d, +b, True{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, st, h, l, Nt.Op.move{}, Some{Nt.Wd.ptr{t, d, a, True{}}}), rx, ox => +f => Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), 0}, st}}, h, l, ps, st, Nt.Wd.ptr{t, d, a, True{}}, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), Op.Al(a), (f, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}, ox)), Ot.cell.move(t, d, b, True{}, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Op.Al(a), Ot.cell.lo(t, d, a, True{}, Pc.Pl.n(p))), Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, True{}}, Nt.Wd.ptr{t, d, a, True{}}, f)), st, h, l, r)))
    case Nt.Wd.ctor{_}: _ => Unit{}
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{_, _}: _ => Unit{}
    case Nt.Wd.fwd{_}: _ => Unit{}
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{+b, +i, +j, False{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, st, h, l, Nt.Op.move{}, Some{Nt.Wd.arr{a, i, j, False{}}}), rx, ox => +f => Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), 0}, st}}, h, l, ps, st, Nt.Wd.arr{a, i, j, False{}}, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), Op.Al(a), (f, Unit{}), {==}, {==}, Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, False{}}, Nt.Wd.arr{a, i, j, False{}}, f))), st, h, l, r)))
    case Nt.Wd.arr{+b, +i, +j, True{}}: Bt.whole(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}, hx, lx, hx => lx => Bt.Done(p, ps, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{hx, 0}, st}}, st, h, l, Nt.Op.move{}, Some{Nt.Wd.arr{a, i, j, True{}}}), rx, ox => +f => Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), 0}, st}}, h, l, ps, st, Nt.Wd.arr{a, i, j, True{}}, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), Op.Al(a), (f, Unit{}), {==}, {==}, Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, True{}}, Nt.Wd.arr{a, i, j, True{}}, f))), st, h, l, r)))
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def size.fun(x: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx)) -> Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u})}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, st, h, l, Nt.Op.size{}, Nt.Op.size.of(Nt.Cell.fun{}, x)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.ctor{_}: _ => Unit{}
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{+c, +f0}:
      match u:
        case False{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(10, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(10, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.fun(d, False{}), st, h, l, r))))
        case True{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(10, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(10, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.fun(d, True{}), st, h, l, r))))
    case Nt.Wd.fwd{_}: _ => Unit{}
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def size.exp(x: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx)) -> Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u})}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, st, h, l, Nt.Op.size{}, Nt.Op.size.of(Nt.Cell.exp{}, x)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.ctor{_}: _ => Unit{}
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{+c, +f0}:
      match u:
        case False{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(11, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(11, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.exp(d, False{}), st, h, l, r))))
        case True{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(11, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(11, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.exp(d, True{}), st, h, l, r))))
    case Nt.Wd.fwd{_}: _ => Unit{}
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def size.frame(x: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx)) -> Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u})}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, st, h, l, Nt.Op.size{}, Nt.Op.size.of(Nt.Cell.frame{}, x)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.ctor{_}: _ => Unit{}
    case Nt.Wd.odd{_}: _ => Unit{}
    case Nt.Wd.lab{_}: _ => Unit{}
    case Nt.Wd.rfl{}: _ => Unit{}
    case Nt.Wd.opq{}: _ => Unit{}
    case Nt.Wd.nil{}: _ => Unit{}
    case Nt.Wd.nat{_}: _ => Unit{}
    case Nt.Wd.word{_, _}: _ => Unit{}
    case Nt.Wd.u32{_}: _ => Unit{}
    case Nt.Wd.fun{_}: _ => Unit{}
    case Nt.Wd.exp{_}: _ => Unit{}
    case Nt.Wd.none{}: _ => Unit{}
    case Nt.Wd.hdr{+c, +f0}:
      match u:
        case False{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, False{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(12, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(12, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.frame(d, False{}), st, h, l, r))))
        case True{}: Bt.whole(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx, hx2 => lx2 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(hx2, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}), rx, ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), Pc.Pl.n(p))) : Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, True{}})}, Con{Fg.El.w{0, U32.shrn(_, 13n)}, st}}, st, h, l, Nt.Op.size{}, Some{Nt.Wd.num{c}}); f => Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(12, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, Nt.Wd.num{c}, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (f, Unit{}), {==}, Wd.hdr.size(c, sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(12, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), Wd.none.frame(d, True{}), st, h, l, r))))
    case Nt.Wd.fwd{_}: _ => Unit{}
    case Nt.Wd.adr{_}: _ => Unit{}
    case Nt.Wd.num{_}: _ => Unit{}
    case Nt.Wd.arr{_, _, _, _}: _ => Unit{}
    case Nt.Wd.flat{_, _}: _ => Unit{}
    case Nt.Wd.slot{_, _}: _ => Unit{}
    case Nt.Wd.raw{_}: _ => Unit{}

def value(o: Nt.Op, +a: Nt.Arg.Of(Nt.Op.first(o)), b: Nt.Arg.Of(Nt.Op.second(o)), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +x: Nt.Wd) -> Bt.Arm(o, a, b, p, ps, x, hx, lx, hy, ly, st, h, l):
  match o a b:
    case Nt.Op.prim{+q} +a +b: Bt.prim(q, a, b, hx, lx, hy, ly, p, ps, st, h, l, r)
    case Nt.Op.plus{} +a +c: +ox => +oy => +f => ((f, Unit{}), Op.plus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Re.fit.if(Nt.Nat.fits(Nat.add(c, a)), Nt.Wd.adr{Nat.add(c, a)}, Nt.Wd.adr{Nat.add(c, a)}, f)), st, h, l, r))
    case Nt.Op.add{} +a +c: +ox => +oy => +f => ((f, Unit{}), Op.add(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Re.fit.if(Nt.Nat.fits(Nat.add(c, a)), Nt.Wd.num{Nat.add(c, a)}, Nt.Wd.num{Nat.add(c, a)}, f)), st, h, l, r))
    case Nt.Op.minus{} +a +c: +ox => +oy => when(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}, p, ps, Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, st, h, l, Nt.Op.minus{}, +g => +f => ((f, Unit{}), Op.minus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), g, Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), Nt.Wd.adr{Nat.sub(a, c)}, Nt.Wd.adr{Nat.sub(a, c)}, f)), st, h, l, r)))
    case Nt.Op.span{} +a +c: +ox => +oy => when(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, p, ps, Con{Fg.El.w{Op.Ah(c), Op.Al(c)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, st, h, l, Nt.Op.span{}, +g => +f => ((f, Unit{}), Op.span(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.adr.fits(c, Pc.Pl.n(p), oy), g, Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), Nt.Wd.num{Nat.sub(a, c)}, Nt.Wd.num{Nat.sub(a, c)}, f)), st, h, l, r)))
    case Nt.Op.sub{} +a +c: +ox => +oy => when(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, p, ps, Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, st, h, l, Nt.Op.sub{}, +g => +f => ((f, Unit{}), Op.sub(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), g, Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), Nt.Wd.num{Nat.sub(a, c)}, Nt.Wd.num{Nat.sub(a, c)}, f)), st, h, l, r)))
    case Nt.Op.at{} +a +c: +ox => +oy => (%Equal.sym(Nt.Wd, Nt.Place.adr(Nt.Place.of(c, a)), Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))}, Oa.place.adr(Nt.Place.of(c, a))) : Bt.Done(p, ps, Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, st, h, l, Nt.Op.at{}, Some{_}); +f => ((f, Unit{}), Op.at(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Op.Place.word(Nt.Place.of(c, a)), Re.fit.if(Nt.Nat.fits(Op.Place.word(Nt.Place.of(c, a))), Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))}, Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))}, f)), st, h, l, r)))
    case Nt.Op.slot{} +a +c: +ox => +oy => +f => ((f, Unit{}), Tw.slot(p, ps, a, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Nat.fits(c), Re.fit.if(Nt.Nat.fits8(a) && Nt.Nat.fits(c), Nt.Wd.slot{a, c}, Nt.Wd.slot{a, c}, f))), st, h, l, r))
    case Nt.Op.half{} +a _: +ox => +f => ((f, Unit{}), Op.half(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Nat.half(a), Re.fit.if(Nt.Nat.fits(Nt.Nat.half(a)), Nt.Wd.num{Nt.Nat.half(a)}, Nt.Wd.num{Nt.Nat.half(a)}, f)), st, h, l, r))
    case Nt.Op.words{} +a _: +ox => +f => ((f, Unit{}), Op.words(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Byte.words(a), Re.fit.if(Nt.Nat.fits(Nt.Byte.words(a)), Nt.Wd.num{Nt.Byte.words(a)}, Nt.Wd.num{Nt.Byte.words(a)}, f)), st, h, l, r))
    case Nt.Op.left{} Nt.Arr{_, _, 0n, _} _: _ => _ => Unit{}
    case Nt.Op.left{} Nt.Arr{+a, +s, 1n+(+j), False{}} _: +ox => +f => ((f, Unit{}), Oy.left.code(p, ps, Op.Al(a), s, j, False{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, False{}}, Nt.Wd.arr{a, s, 1n+j, False{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, False{}}, ox))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, j), Nt.Wd.arr{a, s, j, False{}}, Nt.Wd.arr{a, s, j, False{}}, f)), st, h, l, r))
    case Nt.Op.left{} Nt.Arr{+a, +s, 1n+(+j), True{}} _: +ox => +f => ((f, Unit{}), Oy.left.code(p, ps, Op.Al(a), s, j, True{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, True{}}, Nt.Wd.arr{a, s, 1n+j, True{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, True{}}, ox))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, j), Nt.Wd.arr{a, s, j, False{}}, Nt.Wd.arr{a, s, j, False{}}, f)), st, h, l, r))
    case Nt.Op.right{} Nt.Arr{_, _, 0n, _} _: _ => _ => Unit{}
    case Nt.Op.right{} Nt.Arr{+a, +s, 1n+(+j), False{}} _: +ox => +f => ((f, Unit{}), Oy.right.code(p, ps, Op.Al(a), s, j, False{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, False{}}, Nt.Wd.arr{a, s, 1n+j, False{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, False{}}, ox))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}}, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}}, f)), st, h, l, r))
    case Nt.Op.right{} Nt.Arr{+a, +s, 1n+(+j), True{}} _: +ox => +f => ((f, Unit{}), Oy.right.code(p, ps, Op.Al(a), s, j, True{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, 1n+j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, 1n+j), Nt.Wd.arr{a, s, 1n+j, True{}}, Nt.Wd.arr{a, s, 1n+j, True{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, 1n+j, True{}}, ox))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j), Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}}, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(j), s), j, False{}}, f)), st, h, l, r))
    case Nt.Op.from{} Nt.Arr{+a, +s, +k, False{}} _: +ox => +f => ((f, Unit{}), Oy.from.code(p, ps, Op.Al(a), s, k, False{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, False{}}, Nt.Wd.arr{a, s, k, False{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, False{}}, ox))), st, h, l, r))
    case Nt.Op.from{} Nt.Arr{+a, +s, +k, True{}} _: +ox => +f => ((f, Unit{}), Oy.from.code(p, ps, Op.Al(a), s, k, True{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, True{}}, Nt.Wd.arr{a, s, k, True{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, True{}}, ox))), st, h, l, r))
    case Nt.Op.count{} Nt.Arr{+a, +s, +k, False{}} _: +ox => +_ => Bt.u32.res(U32.from_nat(Nt.Flat.size(k)), p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), 16), Op.Al(a)}, st}, h, l, ps, st, Oy.count.code(p, ps, Op.Al(a), s, k, False{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, False{}}, Nt.Wd.arr{a, s, k, False{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, False{}}, ox))), st, h, l, r))
    case Nt.Op.count{} Nt.Arr{+a, +s, +k, True{}} _: +ox => +_ => Bt.u32.res(U32.from_nat(Nt.Flat.size(k)), p, Em.Op.fin(Nt.Op.count{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Em.Flat.kind(s, k), Tg.Owned(True{}, 16)), Op.Al(a)}, st}, h, l, ps, st, Oy.count.code(p, ps, Op.Al(a), s, k, True{}, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, True{}}, Nt.Wd.arr{a, s, k, True{}}, held(Pc.Pl.n(p), Nt.Wd.arr{a, s, k, True{}}, ox))), st, h, l, r))
    case Nt.Op.num{} U32{+x0} _: +ox => +f => ((f, Unit{}), (%Equal.sym(U32, U32.from_nat(U32.to_nat(U32{x0})), U32{x0}, U321.back(U32{x0})) : Op.Gives(p, Em.Op.fin(Nt.Op.num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 0, _, st); Oy.num.code(p, ps, 2192, U32{x0}, st, h, l, r)))
    case Nt.Op.mul{} +a +c: +ox => +oy => +f => ((f, Unit{}), Oy.mul.code(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.mul(c, a), Re.fit.if(Nt.Nat.fits(Nat.mul(c, a)), Nt.Wd.num{Nat.mul(c, a)}, Nt.Wd.num{Nat.mul(c, a)}, f)), st, h, l, r))
    case Nt.Op.arr{} +a +c: +ox => +oy => By.maybe.of(Nat, Nt.Flat.log(1n+Nt.Flat.depth(), c), z => Bt.Done(p, ps, Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, st, h, l, Nt.Op.arr{}, Maybe.map(&2, Nat, Nt.Wd, k2 => Nt.Wd.arr{a, 0n, k2, True{}}, z)), +ez => _ => Unit{}, +k2 => +ez => +f2 => ((f2, Unit{}), Oy.arr.code(p, ps, a, k2, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k2), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k2), Nt.Wd.arr{a, 0n, k2, True{}}, Nt.Wd.arr{a, 0n, k2, True{}}, f2))), K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(0n, k2), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(0n, k2), Nt.Wd.arr{a, 0n, k2, True{}}, Nt.Wd.arr{a, 0n, k2, True{}}, f2)), Oy.logged(1n+Nt.Flat.depth(), c, k2, ez), st, h, l, r)))
    case Nt.Op.succ{} +c _: +ox => +f => ((f, Unit{}), Tw.succ(p, ps, 2064, c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, f)), st, h, l, r))
    case Nt.Op.data{} Nt.Ptr{+t, +d, +a, False{}} _: +ox => +f => Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}})}, st}, h, l, ps, st, Nt.Wd.ptr{t, True{}, a, False{}}, U32.or(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), 16), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), (f, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}, ox)), Ot.cell.data(t, d, a, False{}, Pc.Pl.n(p), m, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}, ox)), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Op.Al(a), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, True{}, a, False{}}), Ot.cell.lo(t, d, a, False{}, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, True{}, a, False{}}), Op.Al(a), Ot.cell.lo(t, True{}, a, False{}, Pc.Pl.n(p)))), Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), st, h, l, r))
    case Nt.Op.data{} Nt.Ptr{+t, +d, +a, True{}} _: +ox => +f => Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}})}, st}, h, l, ps, st, Nt.Wd.ptr{t, True{}, a, True{}}, U32.or(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), 16), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), (f, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}, ox)), Ot.cell.data(t, d, a, True{}, Pc.Pl.n(p), m, sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}, ox)), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Op.Al(a), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, True{}, a, True{}}), Ot.cell.lo(t, d, a, True{}, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, True{}, a, True{}}), Op.Al(a), Ot.cell.lo(t, True{}, a, True{}, Pc.Pl.n(p)))), Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), st, h, l, r))
    case Nt.Op.q1{} Nt.Ptr{t, +d, +a, +u} _: +ox => {\{Nt.Cell.pair: +q3 => By.bool(u, u22 => Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, u22}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, u22})}, st}, st, h, l, Nt.Op.q1{}, Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}}), +f7 => Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}})}, st}, h, l, ps, st, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}}), 63), 896), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}}), (f7, Unit{}), Ot.pair.q1(q3, d, True{}), {==}, Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, True{}}), st, h, l, r)), +f7 => Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}})}, st}, h, l, ps, st, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}}), 63), 896), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}}), (f7, Unit{}), Ot.pair.q1(q3, d, False{}), {==}, Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q3}, d, a, False{}}), st, h, l, r))); \{Nt.Cell.ctor: _ => _ => (_ => Unit{}); \{Nt.Cell.con: _ => Unit{}; \{Nt.Cell.fun: _ => Unit{}; \{Nt.Cell.exp: _ => Unit{}; \{Nt.Cell.frame: _ => Unit{}; \{}}}}}}} : @t3: Nt.Cell -> Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t3, d, a, u}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t3, d, a, u})}, st}, st, h, l, Nt.Op.q1{}, Nt.Cell.q1(t3, d, a))}(t)
    case Nt.Op.fwd{} +a _: +ox => +f => ((f, Unit{}), Tw.fwd(p, ps, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, f)), st, h, l, r))
    case Nt.Op.odd{} +k _: +ox => +f => Go.with(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))}, st}, h, l, ps, st, Nt.Wd.odd{k}, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 0), 0, (f, sound(Pc.Pl.n(p), Nt.Wd.lab{k}, ox)), Equal.cong(U32, U32, x => Em.Hi(x, 0), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), {==}, Tw.odd(p, ps, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r))
    case Nt.Op.build{} +k 0n: +ox => +oy => +f => Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, st, Nt.Wd.ctor{k}, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 16), 0, (f, sound(Pc.Pl.n(p), Nt.Wd.lab{k}, ox)), Equal.cong(U32, U32, x => Em.Hi(x, 16), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.bare(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r))
    case Nt.Op.build{} +k 1n+(+q): +ox => +oy => when(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, p, ps, Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, st, h, l, Nt.Op.build{}, +g => +f => Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, st, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Em.Wd.ptr.flags(False{}, 1n+q)), 0, (f, (sound(Pc.Pl.n(p), Nt.Wd.lab{k}, ox), ({==}, g))), Equal.cong(U32, U32, x => Em.Hi(x, Em.Wd.ptr.flags(False{}, 1n+q)), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), Ot.cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.cell(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), q, g, st, h, l, r)))
    case Nt.Op.label{} w _: +rx => label(w, p, ps, hx, lx, hy, ly, st, h, l, r, m, rx)
    case Nt.Op.move{} w +a: +rx => +oy => move(w, a, p, ps, hx, lx, hy, ly, st, h, l, r, m, rx, oy)
    case Nt.Op.adr{} w _: +rx => adr(w, p, ps, hx, lx, hy, ly, st, h, l, r, m, rx)
    case Nt.Op.size{} w Nt.Ptr{t, +d, +a, +u}: +rx => +oy => {\{Nt.Cell.ctor: +k3 => +c2 => \{False: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c2))), Op.Al(a), c2, Equal.trans(U32, U32.and(Em.Hi(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c2))), 15), U32.and(Tg.Owned(False{}, Em.Wd.ptr.flags(d, c2)), 15), U32.from_nat(c2), Tg.mask(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c2)), 15, Re.few(Pc.Pl.n(p), k3, m), Tg.owned.seven(False{}, d, c2, K.p2.snd(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}), oy2)))), {==}), Tg.owned.words(False{}, d, c2, K.p2.snd(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}), oy2))))), Wd.some(c2, K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, False{}}), oy2))), st, h, l, r))); \{True: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c2))), Op.Al(a), c2, Equal.trans(U32, U32.and(Em.Hi(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c2))), 15), U32.and(Tg.Owned(True{}, Em.Wd.ptr.flags(d, c2)), 15), U32.from_nat(c2), Tg.mask(Nu.Lab(Pc.Pl.n(p), k3), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c2)), 15, Re.few(Pc.Pl.n(p), k3, m), Tg.owned.seven(True{}, d, c2, K.p2.snd(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}), oy2)))), {==}), Tg.owned.words(True{}, d, c2, K.p2.snd(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n)), K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}), oy2))))), Wd.some(c2, K.p2.snd(Nu.Used(Pc.Pl.n(p), k3), K.P2(K.Yes(Nat.is_lt(0n, c2)), K.Yes(Nat.is_lt(c2, 16n))), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k3, c2}, d, a, True{}}), oy2))), st, h, l, r))); \{}}}; \{Nt.Cell.pair: +q2 => \{False: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Em.Kind.pair(q2), Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, Wd.two(q2, d, False{}), {==}, st, h, l, r))); \{True: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Em.Kind.pair(q2), Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, Wd.two(q2, d, True{}), {==}, st, h, l, r))); \{}}}; \{Nt.Cell.con: \{False: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(9, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, Wd.list(d, False{}), {==}, st, h, l, r))); \{True: +oy2 => (+f6 => ((f6, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(9, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, Wd.list(d, True{}), {==}, st, h, l, r))); \{}}}; \{Nt.Cell.fun: +u0 => +oy2 => size.fun(w, d, a, u0, p, ps, hx, lx, st, h, l, r, m, rx); \{Nt.Cell.exp: +u0 => +oy2 => size.exp(w, d, a, u0, p, ps, hx, lx, st, h, l, r, m, rx); \{Nt.Cell.frame: +u0 => +oy2 => size.frame(w, d, a, u0, p, ps, hx, lx, st, h, l, r, m, rx); \{}}}}}}} : @t2: Nt.Cell -> @u2: Bool -> @+oy2: Re.Ok(Pc.Pl.n(p), Nt.Wd.ptr{t2, d, a, u2}) -> Bt.Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t2, d, a, u2}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t2, d, a, u2})}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, st, h, l, Nt.Op.size{}, Nt.Op.size.of(t2, w))}(t, u, oy)
    case Nt.Op.u32_of_num{} +n _: +ox => {\{True: \{U32: +x02 => (+f8 => ((f8, Unit{}), Ot.u32_of_num.code(p, ps, U32{x02}, st, h, l, r))); \{}}; \{False: \{U32: _ => (_ => Unit{}); \{}}; \{}}} : @b5: Bool -> @u3: U32 -> Bt.Done(p, ps, Con{Fg.El.w{0, u3}, st}, st, h, l, Nt.Op.u32_of_num{}, Nt.Op.u32.of(b5, u3))}(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n))
    case Nt.Op.cons{} +w Nt.Bits{+c, +x0}: +rx => +oy => By.maybe(Bool, Nt.Wd.bit(w), z2 => Bt.Done(p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, z2, False{}))}, st}}, st, h, l, Nt.Op.cons{}, Nt.Op.cons.of(z2, c, x0)), _ => Unit{}, +b2 => +f3 => ((f3, Unit{}), Wo.cons(p, ps, b2, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), Nt.Wd.word{1n+c, WCon{b2, x0}}, Nt.Wd.word{1n+c, WCon{b2, x0}}, f3)), st, h, l, r)))
    case Nt.Op.snoc{} +w Nt.Bits{+c, +x0}: +rx => +oy => By.maybe(Bool, Nt.Wd.bit(w), z3 => Bt.Done(p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, z3, False{}))}, st}}, st, h, l, Nt.Op.snoc{}, Nt.Op.snoc.of(z3, c, x0)), _ => Unit{}, +b3 => +f4 => ((f4, Unit{}), Wo.snoc(p, ps, b3, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b3)}, Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b3)}, f4)), st, h, l, r)))
    case Nt.Op.to_u32{} Nt.Bits{+c, +x0} _: +ox => By.bool.of(Nat.is_eq(c, 32n), b4 => Bt.Done(p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, st, h, l, Nt.Op.to_u32{}, Nt.Op.to_u32.if(b4, Sd.Word.resize(c, 32n, x0))), +ec => +f5 => ((f5, Unit{}), (%Equal.sym(U32, Rl.Hw(c), 6416, (%Equal.sym(Nat, c, 32n, K.eq.nat(c, 32n, ec)) : {Rl.Hw(_) == 6416 : U32}; {==} : {Rl.Hw(c) == 6416 : U32})) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{_, Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st); Tw.to_u32(p, ps, Wo.Low(c, x0), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st))), +ec => _ => Unit{})
    case Nt.Op.share{} +w _: +rx => when(Nt.Wd.is_value(w), Nt.Wd.with_u(w, False{}), p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.share{}, +g => +f => Ow.share.of(w, p, ps, hx, lx, hy, ly, st, h, l, r, m, f, g, Ow.whole(w, Pc.Pl.n(p), hx, lx, g, rx)))
    case Nt.Op.fresh{} +w _: +rx => when(Nt.Wd.has_room(w), Nt.Wd.with_u(w, True{}), p, ps, Con{Fg.El.w{hx, lx}, st}, st, h, l, Nt.Op.fresh{}, +g => +f => Ow.fresh.of(w, p, ps, hx, lx, hy, ly, st, h, l, r, m, f, g, Ow.whole(w, Pc.Pl.n(p), hx, lx, Ow.room.value(w, g), rx)))
    case Nt.Op.keep{} +w +v: +rx => +ry => when(Bool.and(Nt.Wd.is_value(w), Nt.Wd.is_value(v)), Nt.Wd.with_u(w, Bool.and(Nt.Wd.u(w), Nt.Wd.u(v))), p, ps, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, st, h, l, Nt.Op.keep{}, +g => +f => Ow.keep.of(w, v, p, ps, hx, lx, hy, ly, st, h, l, r, m, f, K.and.l(Nt.Wd.is_value(w), Nt.Wd.is_value(v), g), K.and.r(Nt.Wd.is_value(w), Nt.Wd.is_value(v), g), Ow.whole(w, Pc.Pl.n(p), hx, lx, K.and.l(Nt.Wd.is_value(w), Nt.Wd.is_value(v), g), rx), Ow.whole(v, Pc.Pl.n(p), hy, ly, K.and.r(Nt.Wd.is_value(w), Nt.Wd.is_value(v), g), ry)))
    case Nt.Op.own{} +w +v: +rx => +ry => when(Bool.and(Nt.Wd.has_room(w), Nt.Wd.is_value(v)), Nt.Wd.with_u(w, Bool.or(Nt.Wd.u(w), Nt.Wd.u(v))), p, ps, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, st, h, l, Nt.Op.own{}, +g => +f => Ow.own.of(w, v, p, ps, hx, lx, hy, ly, st, h, l, r, m, f, K.and.l(Nt.Wd.has_room(w), Nt.Wd.is_value(v), g), K.and.r(Nt.Wd.has_room(w), Nt.Wd.is_value(v), g), Ow.whole(w, Pc.Pl.n(p), hx, lx, Ow.room.value(w, K.and.l(Nt.Wd.has_room(w), Nt.Wd.is_value(v), g)), rx), Ow.whole(v, Pc.Pl.n(p), hy, ly, K.and.r(Nt.Wd.has_room(w), Nt.Wd.is_value(v), g), ry)))
