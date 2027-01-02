# Link: the fields of a number
# ============================
#
# A constructor with no cell is a number: the code computes its fields from the word.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./compare.bend as Cm
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op3.bend as Wo
import ./sim_prim.bend as Pn
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./steps.bend as Ps
import ./sim_read.bend as Sr
import ./ops_prims.bend as Bt
import ./low.bend as Lo
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/code.bend as C
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/sized.bend as Zsized

# Blocks
# ------

def in.t(p: Pc.Pl, -ps: Pc.Is(), -st: Pc.Els()) -> {Pc.Pl.t(Ps.In(p, ps, st)) == Pc.Pl.t(p) : U32}:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def in.ready(p: Pc.Pl, -ps: Pc.Is(), -st: Pc.Els(), r: Pc.Ready(p)) -> Pc.Ready(Ps.In(p, ps, st)):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      r

# an if pushes the word that the branch of the test c pushes
def branch(+p: Pc.Pl, +c: Bool, +xa: Pc.Is(), +xb: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, g: Sr.Gets(Ps.In(p, ps, st), Bool.pick(Pc.Is(), c, xa, xb), st, h, l, Nil{}, st, w)) ->
  Sr.Gets(p, Con{Em.Instr.if{xa, xb}, ps}, Con{Fg.El.t{c}, st}, h, l, ps, st, w):
  (+hi, a) = g
  (+lo, b) = a
  (r, q) = b
  (hi, (lo, ((%Ps.In.n(p, ps, st) : Re.Is(_, w, hi, lo); r : Re.Is(Pc.Pl.n(p), w, hi, lo)), Ps.if(p, c, xa, xb, ps, st, h, l, Con{Fg.El.w{hi, lo}, st}, q))))

# a code, then one that pushes the word w
def after(+p: Pc.Pl, +xs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ys: Pc.Is(), +su: Pc.Els(), +h2: U32, +l2: U32, +ps: Pc.Is(), +sv: Pc.Els(), +w: Nt.Wd, a: Pc.To(p, xs, st, h, l, ys, su, h2, l2), b: Sr.Gets(p, ys, su, h2, l2, ps, sv, w)) -> Sr.Gets(p, xs, st, h, l, ps, sv, w):
  (+hi, b1) = b
  (+lo, b2) = b1
  (r, q) = b2
  (hi, (lo, (r, Pc.then.of(p, xs, st, h, l, ys, su, h2, l2, ps, Con{Fg.El.w{hi, lo}, sv}, a, q))))

# the code xs is the fragment fs, then ps: what it leaves in the local too
def frag(p: Pc.Pl, -xs: Pc.Is(), +ps: Pc.Is(), +fs: List<&2, Fg.Fr>, +st: Pc.Els(), +h: U32, +l: U32, +su: Pc.Els(), +h2: U32, +l2: U32, +r: Pc.Ready(p),
  c: {Lo.Low.code(xs, Pc.Pl.n(p)) == Fg.Fr.put(Pc.Pl.t(p), fs, Lo.Low.code(ps, Pc.Pl.n(p))) : List<&2, C.As>}, +eq: {Fg.Fr.exec(fs, st, h, l) == Some{Fg.Mc{su, h2, l2}} : Maybe<&2, Fg.Mc>}) -> Pc.To(p, xs, st, h, l, ps, su, h2, l2):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +e, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      %Equal.sym(List<&2, C.As>, Lo.Low.code(xs, n), Fg.Fr.put(t, fs, Lo.Low.code(ps, n)), c) : Fg.Gets(fx, e, _, st, base, ls, t, h, l, s, Fg.Mc{su, h2, l2}, Lo.Low.code(ps, n), z)
      Fg.run(fs, fx, e, t, Lo.Low.code(ps, n), st, base, ls, h, l, s, Fg.Mc{su, h2, l2}, z, r, eq)

# Fields of a number
# ------------------
#
# The word is in the local t.

def succ(+c: Nat, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +hx: U32, +lx: U32, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{1n+c}, hx, lx)) -> Sr.Gets(p, Em.Special.field(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), st, hx, lx, ps, st, Nt.Wd.nat{c}):
  (+ox, qx) = rx
  +t2 = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps)
  +t1 = Em.Special.field(Nt.Special.succ{}, i, Pc.Pl.t(p), ps)
  Go.one(x => y => Sr.Gets(p, t1, st, x, y, ps, st, Nt.Wd.nat{c}), hx, lx, 2064, U32.from_nat(1n+c), qx,
    after(p, t1, st, 2064, U32.from_nat(1n+c), t2, Con{Fg.El.w{2064, U32.from_nat(1n+c)}, st}, 2064, U32.from_nat(1n+c), ps, st, Nt.Wd.nat{c}, frag(p, t1, t2, [Fg.Fr.get{}], st, 2064, U32.from_nat(1n+c), Con{Fg.El.w{2064, U32.from_nat(1n+c)}, st}, 2064, U32.from_nat(1n+c), r, {==}, {==}), (2064, (U32.from_nat(c), ((((%Equal.sym(Bool, Nt.Nat.fits(c), True{}, Lm.fits.back(c, N.fits.pred(32n, c, Cm.nat.fits(1n+c, Pc.Pl.n(p), ox)))) : {Nt.Op.fit(_, Nt.Wd.nat{c}) == Some{Nt.Wd.nat{c}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}), ({==}, {==})), Pn.nat_pred(p, ps, c, Cm.nat.fits(1n+c, Pc.Pl.n(p), ox), st, 2064, U32.from_nat(1n+c), r))))))

def u32(+x0: Word(32n), +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +hx: U32, +lx: U32, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx)) -> Sr.Gets(p, Em.Special.field(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), st, hx, lx, ps, st, Nt.Wd.word{32n, x0}):
  (+ox, qx) = rx
  +t2 = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps)
  +t1 = Em.Special.field(Nt.Special.u32{}, i, Pc.Pl.t(p), ps)
  Go.one(x => y => Sr.Gets(p, t1, st, x, y, ps, st, Nt.Wd.word{32n, x0}), hx, lx, 2192, U32{x0}, qx,
    after(p, t1, st, 2192, U32{x0}, t2, Con{Fg.El.w{2192, U32{x0}}, st}, 2192, U32{x0}, ps, st, Nt.Wd.word{32n, x0}, frag(p, t1, t2, [Fg.Fr.get{}], st, 2192, U32{x0}, Con{Fg.El.w{2192, U32{x0}}, st}, 2192, U32{x0}, r, {==}, {==}), (6416, (U32{x0}, ((({==}, Unit{}), ({==}, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, x0), x0, Zsized.same(32n, x0)) : {U32{x0} == U32{_} : U32}; {==}))), Pu.u32_word(p, ps, U32{x0}, st, 2192, U32{x0}, r))))))

def first(+c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +hx: U32, +lx: U32, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), uf: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(False{}))) -> Sr.Gets(p, Em.Special.field(Nt.Special.wcon{}, 0n, Pc.Pl.t(p), ps), st, hx, lx, ps, st, Nt.Wd.ctor{Nt.Name.bool(b0)}):
  (+ox, qx) = rx
  +t3 = Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(b0)), 16)
  +t2 = Wo.Low(1n+c, WCon{b0, x0})
  -t1 = Em.Special.field(Nt.Special.wcon{}, 0n, Pc.Pl.t(p), ps)
  Go.one(x => y => Sr.Gets(p, t1, st, x, y, ps, st, Nt.Wd.ctor{Nt.Name.bool(b0)}), hx, lx, Rl.Hw(1n+c), t2, qx,
    (t3, (0, ((({==}, By.bool(b0, b => Nu.Used(Pc.Pl.n(p), Nt.Name.bool(b)), ut, uf)), ({==}, {==})), Op.as(p, t1, st, Rl.Hw(1n+c), t2, ps, st, Bool.pick(U32, b0, Pc.hi.Lab(p), Pc.hi.n(p)), Bool.pick(U32, b0, 0, 0), t3, 0, By.bool(b0, b2 => {Bool.pick(U32, b2, Pc.hi.Lab(p), Pc.hi.n(p)) == Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(b2)), 16) : U32}, {==}, {==}), By.bool(b0, b3 => {Bool.pick(U32, b3, 0, 0) == 0 : U32}, {==}, {==}),
        Pc.frag(p, t1, ps, [Fg.Fr.as{C.As.ten{Pc.hi.Lab(p), 0}}, Fg.Fr.as{C.As.ten{Pc.hi.n(p), 0}}, Fg.Fr.get{}, Fg.as.wrap(), Fg.Fr.as{C.As.i32{1}}, Fg.as.bin32(), Fg.Fr.as{C.As.op{C.Op.select{}}}], st, Rl.Hw(1n+c), t2, Con{Fg.El.w{Bool.pick(U32, b0, Pc.hi.Lab(p), Pc.hi.n(p)), Bool.pick(U32, b0, 0, 0)}, st}, Rl.Hw(1n+c), t2, r, {==}, {==}))))))

def less(c: Nat, h: K.Yes(Nat.is_lt(c, 32n))) -> {H.minus(Rl.Hw(1n+c), 128, True{}) == Rl.Hw(c) : U32}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++j:
      K.lt.zero({H.minus(Rl.Hw(33n+j), 128, True{}) == Rl.Hw(32n+j) : U32}, j, h)

def others(+c: Nat, +b0: Bool, +x0: Word(c), +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +hx: U32, +lx: U32, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx)) -> Sr.Gets(p, Em.Special.field(Nt.Special.wcon{}, 1n+i, Pc.Pl.t(p), ps), st, hx, lx, ps, st, Nt.Wd.word{c, x0}):
  (+ox, qx) = rx
  -t7: Nt.Wd = Nt.Wd.word{c, x0}
  -t3 = Em.Special.field(Nt.Special.wcon{}, 1n+i, Pc.Pl.t(p), ps)
  -t2: Nt.Wd = Nt.Wd.word{1n+c, WCon{b0, x0}}
  -t8 = Re.Sound(Pc.Pl.n(p), t2)
  +t1 = Wo.Low(1n+c, WCon{b0, x0})
  +t6 = Fg.Shr.lo(1n, U32.and(Rl.Hw(1n+c), 0), U32.and(t1, 4294967295))
  +t5 = Fg.Shr.hi(1n, U32.and(Rl.Hw(1n+c), 0), U32.and(t1, 4294967295))
  +t4 = H.minus(U32.and(Rl.Hw(1n+c), 4294967295), 128, U32.is_ge(U32.and(t1, 0), 0))
  Go.one(x => y => Sr.Gets(p, t3, st, x, y, ps, st, t7), hx, lx, Rl.Hw(1n+c), t1, qx,
    (Rl.Hw(c), (U32.shr(t1), ((((%Equal.sym(Bool, Nat.is_le(c, 32n), True{}, K.lt.weak(c, 32n, K.le.lt(c, 32n, Lk.word.fits(1n+c, WCon{b0, x0}, t2, K.p2.fst({Nt.Wd.fit(t2) == Some{t2} : Maybe<&2, Nt.Wd>}, t8, ox))))) : {Nt.Op.fit(_, t7) == Some{t7} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(t7) == Some{t7} : Maybe<&2, Nt.Wd>}), Unit{}), ({==}, Pu.tail.low(b0, c, x0, K.le.lt(c, 32n, Lk.word.fits(1n+c, WCon{b0, x0}, t2, K.p2.fst({Nt.Wd.fit(t2) == Some{t2} : Maybe<&2, Nt.Wd>}, t8, ox)))))), Op.both(p, t3, st, Rl.Hw(1n+c), t1, ps, st, U32.or(t4, t5), U32.or(U32.sub(U32.and(t1, 0), 0), t6), Rl.Hw(c), U32.shr(t1), (-t5 = H.minus(Rl.Hw(1n+c), 128, True{}); -t4 = U32.and(Rl.Hw(1n+c), 0); -t3 = Fg.Shr.hi(1n, 0, t1); -t22 = Fg.Shr.lo(1n, 0, t1); -t12 = U32.and(t1, 4294967295); %Equal.sym(U32, U32.and(Rl.Hw(1n+c), 4294967295), Rl.Hw(1n+c), H.u32.and.ones(Rl.Hw(1n+c))) : K.P2({U32.or(H.minus(_, 128, U32.is_ge(U32.and(t1, 0), 0)), Fg.Shr.hi(1n, t4, t12)) == Rl.Hw(c) : U32}, {U32.or(U32.sub(U32.and(t1, 0), 0), Fg.Shr.lo(1n, t4, t12)) == U32.shr(t1) : U32}); %Equal.sym(U32, U32.and(t1, 0), 0, H.u32.and.zero(t1)) : K.P2({U32.or(H.minus(Rl.Hw(1n+c), 128, U32.is_ge(_, 0)), Fg.Shr.hi(1n, t4, t12)) == Rl.Hw(c) : U32}, {U32.or(U32.sub(_, 0), Fg.Shr.lo(1n, t4, t12)) == U32.shr(t1) : U32}); %Equal.sym(U32, t4, 0, H.u32.and.zero(Rl.Hw(1n+c))) : K.P2({U32.or(t5, Fg.Shr.hi(1n, _, t12)) == Rl.Hw(c) : U32}, {U32.or(0, Fg.Shr.lo(1n, _, t12)) == U32.shr(t1) : U32}); %Equal.sym(U32, t12, t1, H.u32.and.ones(t1)) : K.P2({U32.or(t5, Fg.Shr.hi(1n, 0, _)) == Rl.Hw(c) : U32}, {U32.or(0, Fg.Shr.lo(1n, 0, _)) == U32.shr(t1) : U32}); %Equal.sym(U32, t5, Rl.Hw(c), less(c, K.le.lt(c, 32n, Lk.word.fits(1n+c, WCon{b0, x0}, t2, K.p2.fst({Nt.Wd.fit(t2) == Some{t2} : Maybe<&2, Nt.Wd>}, t8, ox))))) : K.P2({U32.or(_, t3) == Rl.Hw(c) : U32}, {U32.or(0, t22) == U32.shr(t1) : U32}); +q = {Fg.shr.lo(1n, t1) : K.P2({t3 == 0 : U32}, {t22 == U32.shrn(t1, 1n) : U32})}; %Equal.sym(U32, t3, 0, K.p2.fst({t3 == 0 : U32}, {t22 == U32.shrn(t1, 1n) : U32}, q)) : K.P2({U32.or(Rl.Hw(c), _) == Rl.Hw(c) : U32}, {U32.or(0, t22) == U32.shr(t1) : U32}); %Equal.sym(U32, t22, U32.shr(t1), K.p2.snd({t3 == 0 : U32}, {t22 == U32.shrn(t1, 1n) : U32}, q)) : K.P2({U32.or(Rl.Hw(c), 0) == Rl.Hw(c) : U32}, {U32.or(0, _) == U32.shr(t1) : U32}); (H.u32.or.zero(Rl.Hw(c)), H.u32.zero.or(U32.shr(t1)))),
        Pc.frag(p, t3, ps, [Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.high{}}}, Fg.as.and(), Fg.Fr.as{C.As.i64{128, 0}}, Fg.as.sub(), Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.as.and(), Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.op(), Fg.as.bin()], st, Rl.Hw(1n+c), t1, Con{Fg.El.w{U32.or(t4, t5), U32.or(U32.sub(U32.and(t1, 0), 0), t6)}, st}, Rl.Hw(1n+c), t1, r, {==}, {==}))))))
