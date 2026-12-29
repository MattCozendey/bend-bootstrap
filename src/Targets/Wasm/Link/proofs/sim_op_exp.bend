# Link: the operation of an expression
# ====================================
#
# With a constant, the code of some operations is shorter (by). op: any operation, when the
# codes of its two parts push their words.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_code.bend as Sc
import ./ops_nat.bend as Bt
import ./uses.bend as Us

# With a constant
# ---------------

def num.fits(+j: Nat, h: {Nt.Wd.is_const(Nt.Wd.num{j}) == True{} : Bool}) -> {N.fits(32n, j) == True{} : Bool}:
  Lm.fits(j, Re.fit.if(Nt.Nat.fits(j), Nt.Wd.num{j}, Nt.Wd.num{j}, La.some.fit(Nt.Wd.fit(Nt.Wd.num{j}), Nt.Wd.num{j}, {==}, h)))

def by.plus.of(+a: Nat, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +e: {Some{Nt.Wd.adr{Nat.add(j, a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{Nat.add(j, a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
        ((fv, Unit{}), Op.plus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Lm.fits(Nat.add(j, a), Re.fit.if(Nt.Nat.fits(Nat.add(j, a)), v, v, fv)), st, h, l, r))))

def by.plus.any(x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      by.plus.of(a, j, fj, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def by.plus.gets(+x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, by.plus.any(x, j, fj, p, ps, hx, lx, st, h, l, w, r, m, rx, K.p2.fst({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), K.p2.snd({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.plus(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Eight.put(j, Em.Put.add(ps)), st, y),
  +e: {Nt.Exp.op.run(Nt.Op.plus{}, a, Some{Nt.Wd.num{j}}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      Sc.seq(p, xs, st, h, l, Em.Eight.put(j, Em.Put.add(ps)), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => by.plus.gets(y, j, fj, p, ps, hx, lx, st, h2, l2, w, r, md, rx, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def by.minus.of(+a: Nat, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +e: {Nt.Op.fit(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{Nat.sub(a, j)} : Nt.Wd}
  +e1 = {Go.it(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, Go.take(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
        ((fv, Unit{}), Op.minus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Go.ok(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, Go.take(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, e)), Lm.fits(Nat.sub(a, j), Re.fit.if(Nt.Nat.fits(Nat.sub(a, j)), v, v, fv)), st, h, l, r))))

def by.minus.any(x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      by.minus.of(a, j, fj, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def by.minus.gets(+x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, by.minus.any(x, j, fj, p, ps, hx, lx, st, h, l, w, r, m, rx, K.p2.fst({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), K.p2.snd({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.minus(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Eight.put(j, Em.Put.sub(ps)), st, y),
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, a, Some{Nt.Wd.num{j}}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      Sc.seq(p, xs, st, h, l, Em.Eight.put(j, Em.Put.sub(ps)), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => by.minus.gets(y, j, fj, p, ps, hx, lx, st, h2, l2, w, r, md, rx, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def by.shln.run(b: Bool, +j: Nat, +eb: {Nat.is_lt(j, 32n) == b : Bool}, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(b, Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, U32.shln(U32{x0}, j), st):
  match b:
    case True{}:
      Pu.u32_shln.by(p, ps, U32{x0}, j, eb, st, h, l, r)
    case False{}:
      Pu.u32_shln.past(p, ps, U32{x0}, j, eb, st, h, l, r)

def by.shln.of(+x0: Word(32n), +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.shln(U32{x0}, j)})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, j))} : Nt.Wd}
  +e1 = {(%Bt.bits.wd(U32.shln(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, j))}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx,
        Go.with(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2192, U32.shln(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shln(U32{x0}, j)), by.shln.run(Nat.is_lt(j, 32n), j, {==}, x0, p, ps, st, h, l, r))))

def by.shln.any(x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      by.shln.of(x0, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def by.shln.gets(+x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, by.shln.any(x, j, p, ps, hx, lx, st, h, l, w, r, m, rx, K.p2.fst({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), K.p2.snd({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.shln(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), st, y),
  +e: {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shln{}}, a, Some{Nt.Wd.nat{j}}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      Sc.seq(p, xs, st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => by.shln.gets(y, j, p, ps, hx, lx, st, h2, l2, w, r, md, rx, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def by.shrn.run(b: Bool, +j: Nat, +eb: {Nat.is_lt(j, 32n) == b : Bool}, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(b, Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, U32.shrn(U32{x0}, j), st):
  match b:
    case True{}:
      Pu.u32_shrn.by(p, ps, U32{x0}, j, eb, st, h, l, r)
    case False{}:
      Pu.u32_shrn.past(p, ps, U32{x0}, j, eb, st, h, l, r)

def by.shrn.of(+x0: Word(32n), +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.shrn(U32{x0}, j)})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, j))} : Nt.Wd}
  +e1 = {(%Bt.bits.wd(U32.shrn(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, j))}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx,
        Go.with(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2192, U32.shrn(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shrn(U32{x0}, j)), by.shrn.run(Nat.is_lt(j, 32n), j, {==}, x0, p, ps, st, h, l, r))))

def by.shrn.any(x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      by.shrn.of(x0, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def by.shrn.gets(+x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, by.shrn.any(x, j, p, ps, hx, lx, st, h, l, w, r, m, rx, K.p2.fst({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q), K.p2.snd({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.shrn(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), st, y),
  +e: {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, a, Some{Nt.Wd.nat{j}}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      Sc.seq(p, xs, st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => by.shrn.gets(y, j, p, ps, hx, lx, st, h2, l2, w, r, md, rx, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

# Operations
# ----------

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Pc.Is()) -> Pc.Is():
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

def plain(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Em.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {x0 == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {y0 == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, st, w):
  (gm, gy) = g
  Sc.op(a, b, x0, y0, ea, eb, o, w, p, ps, st, h, l, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), y, hp, r, md, La.Labs(y, Pc.Pl.n(p)), gm, gy, e, ihx(After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), ihy(Em.Op.fin(o, Pc.Pl.t(p), ps)))

def of(-o: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, +p: Pc.Pl, -hp: Em.Hp, -ps: Pc.Is(), -zs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, +w: Nt.Wd, e: {zs == Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps) : Pc.Is()}, g: Sr.Gets(p, zs, st, h, l, ps, st, w)) -> Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  %e : Sr.Gets(p, _, st, h, l, ps, st, w)
  g

# what Exp.put does with the operation o
def op(o: Nt.Op, y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +c: Nat, +v: {Nt.Exp.is_valid(y, c) == True{} : Bool}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Em.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))),
  +e: {Nt.Exp.op.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(y, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  match o y:
    case Nt.Op.q1{} +y0:
      of(Nt.Op.q1{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.q1{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.q1{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.succ{} +y0:
      of(Nt.Op.succ{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.succ{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.succ{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.cons{} +y0:
      of(Nt.Op.cons{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.cons{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.cons{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.snoc{} +y0:
      of(Nt.Op.snoc{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.snoc{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.snoc{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.to_u32{} +y0:
      of(Nt.Op.to_u32{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.to_u32{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.to_u32{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.label{} +y0:
      of(Nt.Op.label{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.label{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.label{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.build{} +y0:
      of(Nt.Op.build{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.build{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.build{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.odd{} +y0:
      of(Nt.Op.odd{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.odd{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.odd{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.data{} +y0:
      of(Nt.Op.data{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.data{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.data{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_add{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_add{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_add{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_sub{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_sub{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_sub{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_mul{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_mul{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_mul{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_div{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_div{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_div{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_mod{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_mod{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_mod{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_div{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_div{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_div{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_mod{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_mod{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_mod{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_double{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_double{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_double{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_pred{}} +y0:
      of(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.nat_pred{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.nat_pred{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_add{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_add{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_add{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_sub{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_sub{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_sub{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_mul{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_mul{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_mul{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_and{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_and{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_and{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_or{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_or{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_or{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_xor{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_xor{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_xor{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_not{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_not{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_not{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_inc{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_inc{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_inc{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shl{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shl{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shl{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shr{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shr{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shr{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      by.shln(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, j, p, ps, st, h, l, w, r, md, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)), ihx(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)), e)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.loc{+i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.reg{+i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.load{+e2, +i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.field{+k2, +e2, +i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{k2, e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{k2, e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.byte{+e2, +x2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{e2, x2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{e2, x2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.op{+o2, +x2, +y2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{o2, x2, y2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{o2, x2, y2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1670}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1670}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1670}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1670}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1670}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1670}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.none{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.num{n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.num{n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      by.shrn(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, j, p, ps, st, h, l, w, r, md, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)), ihx(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)), e)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.loc{+i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.reg{+i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.load{+e2, +i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.field{+k2, +e2, +i2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{k2, e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{k2, e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.byte{+e2, +x2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{e2, x2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{e2, x2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.op{+o2, +x2, +y2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{o2, x2, y2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{o2, x2, y2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1671}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1671}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1671}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1671}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1671}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1671}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.none{}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.num{n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.num{n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_to_nat{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_count{+c0}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_from_nat{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_fit{+q8}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_u32{+q8}} +y0:
      of(Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_nat{+pn}} +y0:
      of(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.word_nat{pn}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.word_nat{pn}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_word{}} +y0:
      of(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_word{}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_word{}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_tail{+pn}} +y0:
      of(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.word_tail{pn}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.word_tail{pn}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.f32{+pn}} +y0:
      of(Nt.Op.prim{Nt.Prim.f32{pn}}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.f32{pn}}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.f32{pn}}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.move{} +y0:
      of(Nt.Op.move{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.move{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.move{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.adr{} +y0:
      of(Nt.Op.adr{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.adr{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.adr{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.left{} +y0:
      of(Nt.Op.left{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.left{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.left{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.right{} +y0:
      of(Nt.Op.right{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.right{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.right{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.from{} +y0:
      of(Nt.Op.from{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.from{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.from{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.count{} +y0:
      of(Nt.Op.count{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.count{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.count{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.arr{} +y0:
      of(Nt.Op.arr{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.arr{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.arr{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.share{} +y0:
      of(Nt.Op.share{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.share{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.share{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.keep{} +y0:
      of(Nt.Op.keep{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.keep{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.keep{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.own{} +y0:
      of(Nt.Op.own{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.own{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.own{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.fresh{} +y0:
      of(Nt.Op.fresh{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.fresh{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.fresh{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.num{} +y0:
      of(Nt.Op.num{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.num{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.num{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.mul{} +y0:
      of(Nt.Op.mul{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.mul{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.mul{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.fwd{} +y0:
      of(Nt.Op.fwd{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.fwd{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.fwd{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.u32_of_num{} +y0:
      of(Nt.Op.u32_of_num{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.u32_of_num{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.u32_of_num{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.size{} +y0:
      of(Nt.Op.size{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.size{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.size{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      by.plus(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, j, num.fits(j, v), p, ps, st, h, l, w, r, md, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.add(ps))), ihx(Em.Eight.put(j, Em.Put.add(ps))), e)
    case Nt.Op.plus{} Nt.Exp.loc{+i2}:
      of(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.loc{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.loc{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.reg{+i2}:
      of(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.reg{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.reg{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.load{+e2, +i2}:
      of(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.load{e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.load{e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.field{+k2, +e2, +i2}:
      of(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.field{k2, e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.field{k2, e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.byte{+e2, +x2}:
      of(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.byte{e2, x2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.byte{e2, x2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.op{+o2, +x2, +y2}:
      of(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.op{o2, x2, y2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.op{o2, x2, y2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1672}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1672}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1672}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1672}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1672}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1672}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nat{n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nat{n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.none{}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      by.minus(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, j, num.fits(j, v), p, ps, st, h, l, w, r, md, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.sub(ps))), ihx(Em.Eight.put(j, Em.Put.sub(ps))), e)
    case Nt.Op.minus{} Nt.Exp.loc{+i2}:
      of(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.loc{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.loc{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.loc{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.reg{+i2}:
      of(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.reg{i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.reg{i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.reg{i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.load{+e2, +i2}:
      of(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.load{e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.load{e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.load{e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.field{+k2, +e2, +i2}:
      of(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.field{k2, e2, i2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.field{k2, e2, i2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.field{k2, e2, i2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.byte{+e2, +x2}:
      of(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.byte{e2, x2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.byte{e2, x2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.byte{e2, x2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.op{+o2, +x2, +y2}:
      of(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.op{o2, x2, y2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.op{o2, x2, y2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.op{o2, x2, y2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.if{o2, x2, y2, a2, b2}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1673}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1673}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1673}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1673}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1673}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw1673}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.ctor{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.odd{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.lab{k2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.rfl{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.opq{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nil{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nat{n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.nat{n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.word{n2, w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.u32{w2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fun{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.exp{f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.none{}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.none{}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.fwd{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.adr{a2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.raw{bs2}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.at{} +y0:
      of(Nt.Op.at{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.at{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.at{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.span{} +y0:
      of(Nt.Op.span{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.span{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.span{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.add{} +y0:
      of(Nt.Op.add{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.add{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.add{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.sub{} +y0:
      of(Nt.Op.sub{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.sub{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.sub{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.half{} +y0:
      of(Nt.Op.half{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.half{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.half{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.words{} +y0:
      of(Nt.Op.words{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.words{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.words{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.slot{} +y0:
      of(Nt.Op.slot{}, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.slot{}, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.slot{}, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.flat{fw, pg}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1674}}:
      of(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1674}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1674}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1674}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1674}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1674}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1675}}:
      of(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1675}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1675}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1675}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1675}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1675}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1676}}:
      of(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1676}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1676}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1676}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1676}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1676}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1677}}:
      of(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1677}}, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1677}}, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1677}}, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1677}}, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw1677}}, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
