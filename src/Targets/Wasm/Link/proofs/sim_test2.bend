# Link: the code of a test does what the test says, for all tests
# ================================================================
#
# The code of a test comes in two parts, after the word x (mid) and after the word y (fin).
# mid leaves something of x on the stack (Mid), and fin the Bool that Native gives.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./compare.bend as Cm
import ./rels.bend as Rl
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ./sim_test.bend as St
import ../../../../Shared/proofs/u32.bend as U321

# Whole words
# -----------

def word(z: St.Trial, -read: U32 -> U32 -> Bool) ->
  St.Trial.Run(z, read, n => x => read(Re.Hi(n, x), Re.Lw(n, x))):
  match z:
    case St.Trial{+p, +ps, +x, +y, +hx, +lx, +st, +h, +l, +b, +o}:
      +rx => +e => decide => run =>
        +n = Pc.Pl.n(p)
        +w = Se.whole(x, o, y, n, hx, lx, b, rx, e)
        %decide(Se.Whole.ok(n, x, hx, lx, w)) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
        %Fi.hx.eq(x, n, hx, lx, w) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, read(_, Re.Lw(n, x)), st)
        %Fi.lx.eq(x, n, hx, lx, w) : Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, read(hx, _), st)
        run

def small(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.small{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.small{}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(Bool, U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295), Bool.and(U32.is_eq(U32.sub(hx, 2064), 0), U32.is_lt(lx, 4294967295)), Cm.small.of(hx, lx)) : {_ == b : Bool};
      %Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(_, 2064), 0), U32.is_lt(lx, 4294967295)) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), U32.is_lt(_, 4294967295)) == b : Bool};
      Cm.small(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295) == b : Bool}) : {U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.small{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.small(p, ps, hx, lx, st, h, l, r)

# Two words
# ---------

def compare(-p: Pc.Pl, -ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), -h: U32, -l: U32, -b: Bool, -code: Pc.Is(), -v: Bool,
  same: {v == b : Bool}, run: Sh.Fin(p, code, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, v, st)) ->
  Sh.Fin(p, code, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %same : Sh.Fin(p, code, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  run

def rel.bit(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %Rl.bit(x, Pc.Pl.n(p), hx, lx, y, b, rx, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.bit(p, ps, hx, lx, st, h, l, r)

# A Bool and a Word
# -----------------

def unbit.if(a: Bool, b: Bool) -> {Bool.or(a, b) == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(a, b)) : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# x is the constructor True or the constructor False
def bool.of(x: Nt.Wd) -> {Bool.or(Ct.Bare(x, Nt.Name.bool(True{})), Ct.Bare(x, Nt.Name.bool(False{}))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}:
  Nv.wd.at.f(1n, Bool, x, v => Bool.or(Ct.Bare(v, Nt.Name.bool(True{})), Ct.Bare(v, Nt.Name.bool(False{}))), v => Maybe.is_some(&2, Bool, Nt.Wd.bit(v)),
    v => b => {b == Maybe.is_some(&2, Bool, Nt.Wd.bit(v)) : Bool}, _ => {==}, {==},
    +k => unbit.if(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())))

def ok.out(c: Bool, -a: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(c, a) == Some{b} : Maybe<&2, Bool>}) -> {a == Some{b} : Maybe<&2, Bool>}:
  match c:
    case True{}:
      e
    case False{}:
      K.none.some(Bool, {a == Some{b} : Maybe<&2, Bool>}, b, e)

def sort.bits(s: Nt.Sort, -v: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, s), v) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Sort.is_value(s) == True{} : Bool}:
  match s:
    case Nt.Sort.value{}: {==}
    case Nt.Sort.head{}: K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Sort.none{}: K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Sort.raw{}: K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Sort.other{}: K.none.some(Bool, {False{} == True{} : Bool}, b, e)

def vis.bits(x: Nt.Wd, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  sort.bits(Nt.Wd.sort(x), Nt.Test.calc(Nt.Test.bits{}, x, y), b, e)

def bits.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}, +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +uf: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(False{}))) -> Sh.Fin(p, Em.Is.bool(Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.bits{}, y, n, hx, lx, b, rx, e)
  +v = vis.bits(x, y, b, e)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, Nt.Name.bool(True{})), Fi.bare(x, n, hx, lx, m, w, v, Nt.Name.bool(True{}), ut)) : {Bool.or(_, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, Nt.Name.bool(False{})), Fi.bare(x, n, hx, lx, m, w, v, Nt.Name.bool(False{}), uf)) : {Bool.or(Ct.Bare(x, Nt.Name.bool(True{})), _) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool};
      bool.of(x) : {Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}) : {Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}}
  %ee : Sh.Fin(p, Em.Is.bool(Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.bool(Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0)))}, st}, hx, lx, r, {==}, {==})

def bits.of(y: Nt.Wd, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +b: Bool, +hy: U32, +ly: U32, +ry: Re.Is(n, y, hy, ly), +e: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}:
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1683}:
      (o, _) = ry
      (_, h0) = o
      (u, _) = h0
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1683}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1683}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1684}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1684}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1684}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1685}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1685}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1685}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1686}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1686}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1686}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1687}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1687}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1687}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1688}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1688}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1688}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1689}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1689}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1689}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1690}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1690}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1690}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ctor{k}), Se.kind(n, Nt.Wd.ctor{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.odd{k}), Se.kind(n, Nt.Wd.odd{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.lab{k}), Se.kind(n, Nt.Wd.lab{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.rfl{}), Se.kind(n, Nt.Wd.rfl{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.opq{}), Se.kind(n, Nt.Wd.opq{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.nil{}), Se.kind(n, Nt.Wd.nil{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.nat{c}), Se.kind(n, Nt.Wd.nat{c}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.word{c, x0}), Se.kind(n, Nt.Wd.word{c, x0}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 18, 32), Nat.is_lt(c, 32n), Kd.word.room(c, Kd.size(n, c, x0, Se.Whole.ok(n, Nt.Wd.word{c, x0}, hy, ly, ry)))) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      K.some.inj(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Nat.is_lt(c, 32n)), b, e)
    case Nt.Wd.u32{+x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.u32{x0}), Se.kind(n, Nt.Wd.u32{x0}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.fun{f}), Se.kind(n, Nt.Wd.fun{f}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.exp{f}), Se.kind(n, Nt.Wd.exp{f}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1691}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.arr{ax, sx, kx, uw1691}), Se.kind(n, Nt.Wd.arr{ax, sx, kx, uw1691}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(sx, kx), 18, 32), False{}, Ra.past(Em.Flat.kind(sx, kx), 18n, 32n, Re.arr.big(n, ax, sx, kx, uw1691, Se.Whole.ok(n, Nt.Wd.arr{ax, sx, kx, uw1691}, hy, ly, ry)), {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))

def bits.fin(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, +ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  %bits.of(y, x, n, m, b, hy, ly, ry, ok.out(Nt.Test.is_ok(Nt.Test.bits{}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.bits{}, x, y), b, e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, ps, _, st)
  Pc.frag(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 18}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, Con{Fg.El.t{Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32))}, st}, h, l, r, {==}, {==})
