# Link: the operation of an expression
# ====================================
#
# With a constant, the code of some operations is shorter (by). op: any operation, when the
# codes of its two parts push their words.

import Base
import ../../../Native/impl.bend as Nt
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
import ./ops_prims.bend as Bt
import ./uses.bend as Us
import ../../../../Shared/proofs/split.bend as By

# With a constant
# ---------------

def num.fits(+j: Nat, h: {Nt.Wd.is_const(Nt.Wd.num{j}) == True{} : Bool}) -> {N.fits(32n, j) == True{} : Bool}:
  Lm.fits(j, Re.fit.if(Nt.Nat.fits(j), Nt.Wd.num{j}, Nt.Wd.num{j}, La.some.fit(Nt.Wd.fit(Nt.Wd.num{j}), Nt.Wd.num{j}, {==}, h)))

def by.plus.gets(+x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, {\{Nt.Wd.ptr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.ctor: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.odd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.lab: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.rfl: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.opq: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nil: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nat: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.word: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.u32: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fun: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.exp: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.none: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.hdr: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fwd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.adr: +a => \{Tuple: +ox => +qx => +e2 => (+v = {Nt.Wd.adr{Nat.add(j, a)} : Nt.Wd}; +e1 = {e2 : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx, ((fv, Unit{}), Op.plus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Lm.fits(Nat.add(j, a), Re.fit.if(Nt.Nat.fits(Nat.add(j, a)), v, v, fv)), st, h, l, r))))); \{}}; \{Nt.Wd.num: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.slot: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.raw: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.flat: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.arr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @+rx2: Re.Is(Pc.Pl.n(p), x3, hx, lx) -> @+e2: {Nt.Op.calc(Nt.Op.plus{}, x3, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Eight.put(j, Em.Put.add(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)}(x, rx, K.p2.fst({Nt.Op.calc(Nt.Op.plus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.minus.gets(+x: Nt.Wd, +j: Nat, +fj: {N.fits(32n, j) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, {\{Nt.Wd.ptr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.ctor: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.odd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.lab: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.rfl: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.opq: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nil: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nat: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.word: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.u32: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fun: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.exp: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.none: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.hdr: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fwd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.adr: +a => \{Tuple: +ox => +qx => +e2 => (+v = {Nt.Wd.adr{Nat.sub(a, j)} : Nt.Wd}; +e1 = {Go.it(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, Go.take(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, e2)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx, ((fv, Unit{}), Op.minus.by(p, ps, a, j, Cm.adr.fits(a, Pc.Pl.n(p), ox), fj, Go.ok(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, Go.take(Nat.is_le(j, a), Nt.Wd.adr{Nat.sub(a, j)}, w, e2)), Lm.fits(Nat.sub(a, j), Re.fit.if(Nt.Nat.fits(Nat.sub(a, j)), v, v, fv)), st, h, l, r))))); \{}}; \{Nt.Wd.num: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.slot: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.raw: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.flat: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.arr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @+rx2: Re.Is(Pc.Pl.n(p), x3, hx, lx) -> @+e2: {Nt.Op.calc(Nt.Op.minus{}, x3, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Eight.put(j, Em.Put.sub(ps)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)}(x, rx, K.p2.fst({Nt.Op.calc(Nt.Op.minus{}, x, Nt.Wd.num{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.shln.gets(+x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, {\{Nt.Wd.ptr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.ctor: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.odd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.lab: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.rfl: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.opq: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nil: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nat: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.word: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.u32: +x0 => \{Tuple: +ox => +qx => +e2 => (+v = {Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, j))} : Nt.Wd}; +e1 = {(%Bt.bits.wd(U32.shln(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e2 : {Some{Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, j))}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx, Go.with(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2192, U32.shln(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shln(U32{x0}, j)), By.bool.of(Nat.is_lt(j, 32n), b => Op.Gives(p, Em.Shift.by(b, Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, U32.shln(U32{x0}, j), st), +eb => Pu.u32_shln.by(p, ps, U32{x0}, j, eb, st, h, l, r), +eb => Pu.u32_shln.past(p, ps, U32{x0}, j, eb, st, h, l, r)))))); \{}}; \{Nt.Wd.fun: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.exp: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.none: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.hdr: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fwd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.adr: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.num: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.slot: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.raw: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.flat: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.arr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @+rx2: Re.Is(Pc.Pl.n(p), x3, hx, lx) -> @+e2: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x3, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)}(x, rx, K.p2.fst({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

def by.shrn.gets(+x: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +q = {Go.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}, w, e) : K.P2({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>})}
  Sc.good.gets(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w, {\{Nt.Wd.ptr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.ctor: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.odd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.lab: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.rfl: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.opq: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nil: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.nat: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.word: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.u32: +x0 => \{Tuple: +ox => +qx => +e2 => (+v = {Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, j))} : Nt.Wd}; +e1 = {(%Bt.bits.wd(U32.shrn(U32{x0}, j)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e2 : {Some{Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, j))}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}; +fv = {Go.fit(v, w, e1, K.p2.snd({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}; Go.of(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1, Go.one(x2 => y => Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{x2, y}, st}, h, l, ps, v, st), hx, lx, 2192, U32{x0}, qx, Go.with(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2192, U32.shrn(U32{x0}, j), ({==}, Unit{}), {==}, Bt.bits.of(U32.shrn(U32{x0}, j)), By.bool.of(Nat.is_lt(j, 32n), b => Op.Gives(p, Em.Shift.by(b, Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, 2192, U32.shrn(U32{x0}, j), st), +eb => Pu.u32_shrn.by(p, ps, U32{x0}, j, eb, st, h, l, r), +eb => Pu.u32_shrn.past(p, ps, U32{x0}, j, eb, st, h, l, r)))))); \{}}; \{Nt.Wd.fun: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.exp: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.none: +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.hdr: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.fwd: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.adr: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.num: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.slot: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.raw: _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.flat: _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{Nt.Wd.arr: _ => _ => _ => _ => +rx2 => +e2 => K.none.some(Nt.Wd, Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e2); \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @+rx2: Re.Is(Pc.Pl.n(p), x3, hx, lx) -> @+e2: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x3, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)}(x, rx, K.p2.fst({Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Wd.nat{j}) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q)))

# Operations
# ----------

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Pc.Is()) -> Pc.Is():
  Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

def plain(+o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Nt.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {x0 == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {y0 == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, st, w):
  (gm, gy) = g
  Sc.op(a, b, x0, y0, ea, eb, o, w, p, ps, st, h, l, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), y, hp, r, md, La.Labs(y, Pc.Pl.n(p)), gm, gy, e, ihx(After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), ihy(Em.Op.fin(o, Pc.Pl.t(p), ps)))

def of(-o: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, +p: Pc.Pl, -hp: Em.Hp, -ps: Pc.Is(), -zs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, +w: Nt.Wd, e: {zs == Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps) : Pc.Is()}, g: Sr.Gets(p, zs, st, h, l, ps, st, w)) -> Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  %e : Sr.Gets(p, _, st, h, l, ps, st, w)
  g

# what Exp.put does with the operation o
def op(o: Nt.Op, y: Nt.Exp, +x: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +c: Nat, +v: {Nt.Exp.is_valid(y, c) == True{} : Bool}, g: K.P2(Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), La.Opt(Nt.Op.is_two(o), La.Labs(y, Pc.Pl.n(p)))),
  +e: {Nt.Exp.op.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(x, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, qs), st, h, l, qs, st, c),
  ihy: @+qs: Pc.Is() -> @+c: Nt.Wd -> @ec: {Nt.Exp.run(y, ws, m, gs, pages) == Some{c} : Maybe<&2, Nt.Wd>} -> @g2: La.Labs(y, Pc.Pl.n(p)) -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), su, h1, l1, qs, su, c)) ->
  Sr.Gets(p, Em.Exp.put(Nt.Exp.op{o, x, y}, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  match o y:
    case Nt.Op.q1{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.succ{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.cons{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.snoc{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.to_u32{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.label{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.build{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.odd{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.data{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_add{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_sub{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_mul{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_div{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_mod{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_div{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_mod{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_double{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.nat_pred{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_add{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_sub{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_mul{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_and{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_or{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_xor{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_not{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_inc{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shl{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shr{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      By.maybe.of(Nt.Wd, Nt.Exp.run(x, ws, m, gs, pages), a4 => @+e5: {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shln{}}, a4, Some{Nt.Wd.nat{j}}) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)), st, h, l, ps, st, w), +ea3 => +e5 => K.none.some(Nt.Wd, Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)), st, h, l, ps, st, w), w, e5), +y5 => +ea3 => +e5 => Sc.seq(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)), st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), st, y5, ps, st, w, ihx(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps))(y5, ea3), hx3 => lx3 => rx3 => h23 => l23 => by.shln.gets(y5, j, p, ps, hx3, lx3, st, h23, l23, w, r, md, rx3, e5)))(e)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.loc{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.reg{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.load{+e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.field{+k2, +e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.byte{+e2, +x2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.op{+o2, +x2, +y2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1670}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.none{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      By.maybe.of(Nt.Wd, Nt.Exp.run(x, ws, m, gs, pages), a5 => @+e6: {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, a5, Some{Nt.Wd.nat{j}}) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)), st, h, l, ps, st, w), +ea4 => +e6 => K.none.some(Nt.Wd, Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)), st, h, l, ps, st, w), w, e6), +y6 => +ea4 => +e6 => Sc.seq(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)), st, h, l, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), st, y6, ps, st, w, ihx(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps))(y6, ea4), hx4 => lx4 => rx4 => h24 => l24 => by.shrn.gets(y6, j, p, ps, hx4, lx4, st, h24, l24, w, r, md, rx4, e6)))(e)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.loc{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.reg{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.load{+e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.field{+k2, +e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.byte{+e2, +x2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.op{+o2, +x2, +y2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1671}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.none{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_to_nat{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_count{+c0}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_from_nat{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_fit{+q8}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_u32{+q8}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_nat{+pn}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_word{}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.word_tail{+pn}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.f32{+pn}} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.move{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.adr{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.left{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.right{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.from{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.count{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.arr{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.share{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.keep{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.own{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.fresh{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.num{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.mul{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.fwd{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.u32_of_num{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.size{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      By.maybe.of(Nt.Wd, Nt.Exp.run(x, ws, m, gs, pages), a => @+e3: {Nt.Exp.op.run(Nt.Op.plus{}, a, Some{Nt.Wd.num{j}}) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.add(ps))), st, h, l, ps, st, w), +ea => +e3 => K.none.some(Nt.Wd, Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.add(ps))), st, h, l, ps, st, w), w, e3), +y3 => +ea => +e3 => Sc.seq(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.add(ps))), st, h, l, Em.Eight.put(j, Em.Put.add(ps)), st, y3, ps, st, w, ihx(Em.Eight.put(j, Em.Put.add(ps)))(y3, ea), hx => lx => rx => h2 => l2 => by.plus.gets(y3, j, num.fits(j, v), p, ps, hx, lx, st, h2, l2, w, r, md, rx, e3)))(e)
    case Nt.Op.plus{} Nt.Exp.loc{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.reg{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.load{+e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.field{+k2, +e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.byte{+e2, +x2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.op{+o2, +x2, +y2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1672}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.none{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      By.maybe.of(Nt.Wd, Nt.Exp.run(x, ws, m, gs, pages), a3 => @+e4: {Nt.Exp.op.run(Nt.Op.minus{}, a3, Some{Nt.Wd.num{j}}) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.sub(ps))), st, h, l, ps, st, w), +ea2 => +e4 => K.none.some(Nt.Wd, Sr.Gets(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.sub(ps))), st, h, l, ps, st, w), w, e4), +y4 => +ea2 => +e4 => Sc.seq(p, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Eight.put(j, Em.Put.sub(ps))), st, h, l, Em.Eight.put(j, Em.Put.sub(ps)), st, y4, ps, st, w, ihx(Em.Eight.put(j, Em.Put.sub(ps)))(y4, ea2), hx2 => lx2 => rx2 => h22 => l22 => by.minus.gets(y4, j, num.fits(j, v), p, ps, hx2, lx2, st, h22, l22, w, r, md, rx2, e4)))(e)
    case Nt.Op.minus{} Nt.Exp.loc{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.reg{+i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.load{+e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.field{+k2, +e2, +i2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.byte{+e2, +x2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.op{+o2, +x2, +y2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw1673}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.none{}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.at{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.span{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.add{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.sub{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.half{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.words{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.slot{} +y0:
      of(o, x, y0, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y0, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y0, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y0, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.flat{+fw, +pg}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1674}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1675}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1676}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw1677}}:
      of(o, x, y, p, hp, ps, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, After(o, y, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, w, {==},
        plain(o, y, x, p, ps, st, h, l, w, r, md, hp, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, g, e, ihx, ihy))
