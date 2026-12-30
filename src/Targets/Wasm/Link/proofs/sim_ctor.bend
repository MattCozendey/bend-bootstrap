# Link: the code of a test of constructors does what the test says
# ================================================================
#
# For the constructors that can be numbers, the code looks for both forms. count, exact and
# ctor go through the ways that Emit has (Nt.Special, how many fields); for each one, the
# code gives one Bool of the halves of the word (finds.bend), which is what Native says.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./range.bend as Ra
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./asks_ctor.bend as Ac
import ./asks_count.bend as An
import ./asks_exact.bend as Ae
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ./uses.bend as Us
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Compiler/Native/proofs/view.bend as Nv

# The words of the tests
# ----------------------

def vis.if(ok: Bool, -r: Maybe<&2, Bool>, -b: Bool) -> Type:
  match ok:
    case True{}: {r == Some{b} : Maybe<&2, Bool>} -> {True{} == True{} : Bool}
    case False{}: {None{} == Some{b} : Maybe<&2, Bool>} -> {False{} == True{} : Bool}

def vis.step(ok: Bool, -r: Maybe<&2, Bool>, -b: Bool) -> vis.if(ok, r, b):
  match ok:
    case True{}: _ => {==}
    case False{}: e => K.none.some(Bool, {False{} == True{} : Bool}, b, e)

def vis.ctor(x: Nt.Wd, -k: Tb.Key(), -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_seen(x) == True{} : Bool}:
  Nv.wd.at.f(99n, Type, x, v => {Nt.Test.run(Nt.Test.ctor{k}, v, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.is_seen(v) == True{} : Bool},
    v => vis.if(Ct.is_seen(v), Nt.Test.run(Nt.Test.ctor{k}, v, y), b), _ => T => T, v => vis.step(Ct.is_seen(v), Nt.Test.run(Nt.Test.ctor{k}, v, y), b), {==}, Unit{})(e)

def vis.count(x: Nt.Wd, -k: Tb.Key(), -i: Nat, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  Nv.wd.at.f(99n, Type, x, v => {Nt.Test.run(Nt.Test.count{k, i}, v, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.is_value(v) == True{} : Bool},
    v => vis.if(Ct.is_value(v), Nt.Test.run(Nt.Test.count{k, i}, v, y), b), _ => T => T, v => vis.step(Ct.is_value(v), Nt.Test.run(Nt.Test.count{k, i}, v, y), b), {==}, Unit{})(e)

def vis.exact(x: Nt.Wd, -k: Tb.Key(), -i: Nat, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  Nv.wd.at.f(99n, Type, x, v => {Nt.Test.run(Nt.Test.exact{k, i}, v, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.is_value(v) == True{} : Bool},
    v => vis.if(Ct.is_value(v), Nt.Test.run(Nt.Test.exact{k, i}, v, y), b), _ => T => T, v => vis.step(Ct.is_value(v), Nt.Test.run(Nt.Test.exact{k, i}, v, y), b), {==}, Unit{})(e)

# Shared fragment lemmas
# ----------------------

def ctor.uk(s: Nt.Special, -k: Tb.Key(), -t: U32, -ps: Pc.Is(), -n: Nu.Nums, g: Us.Knows(Em.Is.ctor(s, k, t, ps), n)) -> Nu.Used(n, k):
  match s:
    case Nt.Special.zero{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.succ{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.wnil{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.wcon{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.u32{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)
    case Nt.Special.none{}: K.p2.fst(Nu.Used(n, k), Us.Knows(ps, n), g)

def or.eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, -r: Bool, e1: {a == c : Bool}, e2: {b == d : Bool}, h: {Bool.or(c, d) == r : Bool}) -> {Bool.or(a, b) == r : Bool}:
  %Equal.sym(Bool, a, c, e1) : {Bool.or(_, b) == r : Bool}
  %Equal.sym(Bool, b, d, e2) : {Bool.or(c, _) == r : Bool}
  h

def and.not.eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, -r: Bool, e1: {a == c : Bool}, e2: {b == d : Bool}, h: {Bool.and(Bool.not(c), d) == r : Bool}) -> {Bool.and(Bool.not(a), b) == r : Bool}:
  %Equal.sym(Bool, a, c, e1) : {Bool.and(Bool.not(_), b) == r : Bool}
  %Equal.sym(Bool, b, d, e2) : {Bool.and(Bool.not(c), _) == r : Bool}
  h

def exact.eq(-a1: Bool, -a2: Bool, -b1: Bool, -b2: Bool, -c1: Bool, -c2: Bool, -d1: Bool, -d2: Bool, -r: Bool,
  e1: {a1 == c1 : Bool}, e2: {a2 == c2 : Bool}, e3: {b1 == d1 : Bool}, e4: {b2 == d2 : Bool},
  h: {Bool.and(Bool.or(c1, c2), Bool.or(d1, d2)) == r : Bool}) -> {Bool.and(Bool.or(a1, a2), Bool.or(b1, b2)) == r : Bool}:
  %Equal.sym(Bool, a1, c1, e1) : {Bool.and(Bool.or(_, a2), Bool.or(b1, b2)) == r : Bool}
  %Equal.sym(Bool, a2, c2, e2) : {Bool.and(Bool.or(c1, _), Bool.or(b1, b2)) == r : Bool}
  %Equal.sym(Bool, b1, d1, e3) : {Bool.and(Bool.or(c1, c2), Bool.or(_, b2)) == r : Bool}
  %Equal.sym(Bool, b2, d2, e4) : {Bool.and(Bool.or(c1, c2), Bool.or(d1, _)) == r : Bool}
  h

def frag.plain(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {U32.is_eq(U32.and(hx, 63), 16) == b : Bool}) -> Sh.Fin(p, Em.Is.count(0n, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.count(0n, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count(0n, ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.and(hx, 63), 16)}, st}, h, l, r, {==}, {==})

def frag.counts(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +q: Nat, +r: Pc.Ready(p), ee: {U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)) == b : Bool}) -> Sh.Fin(p, Em.Is.count.if(True{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.count.if(True{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count.if(True{}, 1n+q, ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))}, st}, h, l, r, {==}, {==})

def frag.count.many(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +q: Nat, +r: Pc.Ready(p), ee: {U321.Lt(hx, lx, 0, 0) == b : Bool}) -> Sh.Fin(p, Em.Is.count.if(False{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.count.if(False{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count.if(False{}, 1n+q, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def frag.same0(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def frag.samek(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +q: Nat, +r: Pc.Ready(p), ee: {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.either(ps))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.either(ps))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.either(ps))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def frag.not0(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def frag.notk(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +q: Nat, +r: Pc.Ready(p), ee: {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def frag.notm(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +q: Nat, +r: Pc.Ready(p), ee: {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

def frag.bare(+p: Pc.Pl, +ps: Pc.Is(), +k: Tb.Key(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def frag.celled(+p: Pc.Pl, +ps: Pc.Is(), +k: Tb.Key(), +q: Nat, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def frag.exact.many(+p: Pc.Pl, +ps: Pc.Is(), +k: Tb.Key(), +q: Nat, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), ee: {U321.Lt(hx, lx, 0, 0) == b : Bool}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

# The label
# ---------

def ctor.of(s: Nt.Special, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.ctor(s, k, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s says g:
    case Nt.Special.zero{} sy g0:
      +n = Pc.Pl.n(p)
      +fl = Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.zero{}, k, 0, Nil{}, n, g0))
      +ee = or.eq(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, k), b, Fi.zero(x, n, hx, lx, m, w, v), fl,
        (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), sy) : {Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, _)) == b : Bool}; Ac.ctor.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%sy : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e))))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.succ{} sy g0:
      +n = Pc.Pl.n(p)
      +fl = Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.succ{}, k, 0, Nil{}, n, g0))
      +ee = or.eq(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, k), b, Fi.succ(x, n, hx, lx, m, w, v), fl,
        (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), sy) : {Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, _)) == b : Bool}; Ac.ctor.succ(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%sy : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e))))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wnil{} sy g0:
      +n = Pc.Pl.n(p)
      +fl = Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.wnil{}, k, 0, Nil{}, n, g0))
      +ee = or.eq(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, k), b, Fi.wnil(x, n, hx, lx, m, w, v), fl,
        (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), sy) : {Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, _)) == b : Bool}; Ac.ctor.wnil(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%sy : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e))))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2320, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wcon{} sy g0:
      +n = Pc.Pl.n(p)
      +fl = Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.wcon{}, k, 0, Nil{}, n, g0))
      +ee = or.eq(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, k), b, Fi.wcon(x, n, hx, lx, m, w, v), fl,
        (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), sy) : {Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, _)) == b : Bool}; Ac.ctor.wcon(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%sy : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e))))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 19}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.u32{} sy g0:
      +n = Pc.Pl.n(p)
      +fl = Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.u32{}, k, 0, Nil{}, n, g0))
      +ee = or.eq(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, k), b, Fi.u32(x, n, hx, lx, m, w, v), fl,
        (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), sy) : {Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, _)) == b : Bool}; Ac.ctor.u32(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%sy : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e))))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 17}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.none{} sy g0:
      +n = Pc.Pl.n(p)
      +ee = Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), Ct.Lab(x, k), b, Fi.label(x, n, hx, lx, m, w, v, k, ctor.uk(Nt.Special.none{}, k, 0, Nil{}, n, g0)), Ac.none(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, sy, e))
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))}, st}, h, l, r, {==}, {==})

# How many fields
# ---------------

def count.none.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count.if(few, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few hq:
    case True{} hq0:
      +n = Pc.Pl.n(p)
      frag.counts(p, ps, hx, lx, st, h, l, b, q, r, Equal.trans(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), b, Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq0), An.none.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq0, e)))
    case False{} hq0:
      +n = Pc.Pl.n(p)
      frag.count.many(p, ps, hx, lx, st, h, l, b, q, r, Equal.trans(Bool, U321.Lt(hx, lx, 0, 0), False{}, b, Fi.never(hx, lx), An.none.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq0, e)))

def count.none(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i e:
    case 0n e0:
      +n = Pc.Pl.n(p)
      frag.plain(p, ps, hx, lx, st, h, l, b, r, Equal.trans(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), b, Fi.plain(x, n, hx, lx, m, w, v), An.none.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, e0)))
    case 1n++q e0: count.none.q(Nat.is_lt(q, 15n), p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, says, e0)

def count.sp.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool},
  hs: @+hq1: {Nat.is_lt(q, 15n) == True{} : Bool} -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+q)) == b : Bool},
  hm: @+hq1: {Nat.is_lt(q, 15n) == False{} : Bool} -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few hq:
    case True{} hq0:
      +n = Pc.Pl.n(p)
      frag.notk(p, ps, hx, lx, st, h, l, b, q, r, and.not.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Packed(x), Ct.Counts(x, 1n+q), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq0), hs(hq0)))
    case False{} hq0:
      +n = Pc.Pl.n(p)
      frag.notm(p, ps, hx, lx, st, h, l, b, q, r, and.not.eq(U321.Lt(hx, lx, 8192, 0), U321.Lt(hx, lx, 0, 0), Ct.Packed(x), False{}, b, Fi.packed(x, n, hx, lx, m, w, v), Fi.never(hx, lx), hm(hq0)))

def count.sp.other(i: Nat, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +d: {Nat.is_eq(c0, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  hz: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool},
  hs: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+q)) == b : Bool},
  hm: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}) -> Sh.Fin(p, Em.Is.fields.if(False{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i d e:
    case 0n d0 e0:
      +n = Pc.Pl.n(p)
      frag.not0(p, ps, hx, lx, st, h, l, b, r, and.not.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16), Ct.Packed(x), Ct.Plain(x), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.plain(x, n, hx, lx, m, w, v), hz(d0, e0)))
    case 1n++q dq eq: count.sp.q(Nat.is_lt(q, 15n), p, ps, x, hx, lx, st, h, l, b, r, m, w, v, q, {==}, hq => hs(q, hq, dq, eq), hq => hm(q, hq, dq, eq))

def count.sp(same: Bool, +c0: Nat, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +d: {Nat.is_eq(c0, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_same: @+e0: {Nt.Test.run(Nt.Test.count{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.fields.if(True{}, c0, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  hz: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool},
  hs: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+q)) == b : Bool},
  hm: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}) -> Sh.Fin(p, Em.Is.fields.if(same, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same d:
    case True{} d0:
      +c = K.eq.nat(c0, i, d0)
      %c : Sh.Fin(p, Em.Is.fields.if(True{}, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      on_same((%Equal.sym(Nat, c0, i, c) : {Nt.Test.run(Nt.Test.count{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e))
    case False{} d0: count.sp.other(i, c0, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, d0, e, hz, hs, hm)

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s says:
    case Nt.Special.zero{} sy:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      count.sp(Nat.is_eq(0n, i), 0n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, {==}, e,
        +e0 => frag.same0(p, ps, hx, lx, st, h, l, b, r, or.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16), Ct.Packed(x), Ct.Plain(x), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.plain(x, n, hx, lx, m, w, v), An.zero.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)))),
        +d0 => +e0 => An.zero.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)),
        +q => +hq => +dq => +eq => An.zero.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)),
        +q => +hq => +dq => +eq => An.zero.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.succ{} sy:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      count.sp(Nat.is_eq(1n, i), 1n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, {==}, e,
        +e0 => frag.samek(p, ps, hx, lx, st, h, l, b, 0n, r, or.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n)), Ct.Packed(x), Ct.Counts(x, 1n), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.counts(x, n, hx, lx, m, w, v, 1n, {==}), An.succ.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)))),
        +d0 => +e0 => An.succ.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)),
        +q => +hq => +dq => +eq => An.succ.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)),
        +q => +hq => +dq => +eq => An.succ.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.wnil{} sy:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      count.sp(Nat.is_eq(0n, i), 0n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, {==}, e,
        +e0 => frag.same0(p, ps, hx, lx, st, h, l, b, r, or.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16), Ct.Packed(x), Ct.Plain(x), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.plain(x, n, hx, lx, m, w, v), An.wnil.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)))),
        +d0 => +e0 => An.wnil.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)),
        +q => +hq => +dq => +eq => An.wnil.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)),
        +q => +hq => +dq => +eq => An.wnil.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.wcon{} sy:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      count.sp(Nat.is_eq(2n, i), 2n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, {==}, e,
        +e0 => frag.samek(p, ps, hx, lx, st, h, l, b, 1n, r, or.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(2n)), Ct.Packed(x), Ct.Counts(x, 2n), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.counts(x, n, hx, lx, m, w, v, 2n, {==}), An.wcon.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.count{_, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)))),
        +d0 => +e0 => An.wcon.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)),
        +q => +hq => +dq => +eq => An.wcon.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)),
        +q => +hq => +dq => +eq => An.wcon.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.u32{} sy:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      count.sp(Nat.is_eq(1n, i), 1n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, {==}, e,
        +e0 => frag.samek(p, ps, hx, lx, st, h, l, b, 0n, r, or.eq(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n)), Ct.Packed(x), Ct.Counts(x, 1n), b, Fi.packed(x, n, hx, lx, m, w, v), Fi.counts(x, n, hx, lx, m, w, v, 1n, {==}), An.u32.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)))),
        +d0 => +e0 => An.u32.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0)),
        +q => +hq => +dq => +eq => An.u32.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)),
        +q => +hq => +dq => +eq => An.u32.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.none{} sy:
      count.none(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, sy, e)

# Both
# ----

def exact.cell.q(few: Bool, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == few : Bool}, g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), Pc.Pl.n(p)),
  hs: @+hq1: {Nat.is_lt(q, 15n) == True{} : Bool} -> {Ct.Celled(x, k, 1n+q) == b : Bool},
  hm: @+hq1: {Nat.is_lt(q, 15n) == False{} : Bool} -> {False{} == b : Bool}) -> Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match few hq g:
    case True{} hq0 g0:
      +n = Pc.Pl.n(p)
      frag.celled(p, ps, k, q, hx, lx, st, h, l, b, r, Equal.trans(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), b, Fi.celled(x, n, hx, lx, m, w, v, k, K.p2.fst(Nu.Used(n, k), Unit, g0), 1n+q, hq0), hs(hq0)))
    case False{} hq0 _: frag.exact.many(p, ps, k, q, hx, lx, st, h, l, b, r, Equal.trans(Bool, U321.Lt(hx, lx, 0, 0), False{}, b, Fi.never(hx, lx), hm(hq0)))

def exact.cell(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), g: Us.Knows(Em.Is.cell(i, k, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  hz: @+e0: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Bare(x, k) == b : Bool},
  hs: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Celled(x, k, 1n+q) == b : Bool},
  hm: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i g e:
    case 0n g0 e0:
      +n = Pc.Pl.n(p)
      frag.bare(p, ps, k, hx, lx, st, h, l, b, r, Equal.trans(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), b, Fi.bare(x, n, hx, lx, m, w, v, k, K.p2.fst(Nu.Used(n, k), Unit, g0)), hz(e0)))
    case 1n++q g0 eq: exact.cell.q(Nat.is_lt(q, 15n), p, ps, x, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, g0, hq => hs(q, hq, eq), hq => hm(q, hq, eq))

def exact.cell.d(i: Nat, +c0: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), g: Us.Knows(Em.Is.cell(i, k, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(c0, i) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  hz: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Bare(x, k) == b : Bool},
  hs: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Celled(x, k, 1n+q) == b : Bool},
  hm: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match i g d e:
    case 0n g0 d0 e0:
      +n = Pc.Pl.n(p)
      frag.bare(p, ps, k, hx, lx, st, h, l, b, r, Equal.trans(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), b, Fi.bare(x, n, hx, lx, m, w, v, k, K.p2.fst(Nu.Used(n, k), Unit, g0)), hz(d0, e0)))
    case 1n++q g0 dq eq: exact.cell.q(Nat.is_lt(q, 15n), p, ps, x, hx, lx, st, h, l, b, r, m, w, v, k, q, {==}, g0, hq => hs(q, hq, dq, eq), hq => hm(q, hq, dq, eq))

def exact.sp(same: Bool, +s0: Nt.Special, +c0: Nat, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), g: Us.Knows(Em.Is.exact.if(same, s0, k, i, 0, Nil{}), Pc.Pl.n(p)), +d: {Nat.is_eq(c0, i) == same : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  on_same: @+uk: Nu.Used(Pc.Pl.n(p), k) -> @+e0: {Nt.Test.run(Nt.Test.exact{k, c0}, x, y) == Some{b} : Maybe<&2, Bool>} -> Sh.Fin(p, Em.Is.exact.if(True{}, s0, k, c0, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
  hz: @+d0: {Nat.is_eq(c0, 0n) == False{} : Bool} -> @+e0: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Bare(x, k) == b : Bool},
  hs: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == True{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {Ct.Celled(x, k, 1n+q) == b : Bool},
  hm: @+q: Nat -> @+hq: {Nat.is_lt(q, 15n) == False{} : Bool} -> @+dq: {Nat.is_eq(c0, 1n+q) == False{} : Bool} -> @+eq: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> Sh.Fin(p, Em.Is.exact.if(same, s0, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match same g d:
    case True{} g0 d0:
      +c = K.eq.nat(c0, i, d0)
      %c : Sh.Fin(p, Em.Is.exact.if(True{}, s0, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st)
      on_same(ctor.uk(s0, k, 0, Em.Put.get(0, Em.Is.packed(Em.Put.get(0, Em.Is.cell(c0, k, Em.Put.either(Em.Put.both(Nil{})))))), Pc.Pl.n(p), (%Equal.sym(Nat, c0, i, c) : Us.Knows(Em.Is.exact.if(True{}, s0, k, _, 0, Nil{}), Pc.Pl.n(p)); g0)), (%Equal.sym(Nat, c0, i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e))
    case False{} g0 d0:
      exact.cell.d(i, c0, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, d0, e, hz, hs, hm)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s says g:
    case Nt.Special.zero{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w); +vs = Ct.seen(x, v)
      exact.sp(Nat.is_eq(0n, i), Nt.Special.zero{}, 0n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, {==}, e,
        +uk => +e0 =>
          +ee = exact.eq(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, k), Ct.Packed(x), Ct.Bare(x, k), b, Fi.zero(x, n, hx, lx, m, w, vs), Fi.label(x, n, hx, lx, m, w, vs, k, uk), Fi.packed(x, n, hx, lx, m, w, v), Fi.bare(x, n, hx, lx, m, w, v, k, uk),
            (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), sy) : {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Bare(x, _))) == b : Bool}; Ae.zero.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))))
          %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
          Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0))))}, st}, hx, lx, r, {==}, {==}),
        +d0 => +e0 => (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), sy) : {Ct.Bare(x, _) == b : Bool}; Ae.zero.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))),
        +q => +hq => +dq => +eq => (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), sy) : {Ct.Celled(x, _, 1n+q) == b : Bool}; Ae.zero.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq))),
        +q => +hq => +dq => +eq => Ae.zero.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.succ{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w); +vs = Ct.seen(x, v)
      exact.sp(Nat.is_eq(1n, i), Nt.Special.succ{}, 1n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, {==}, e,
        +uk => +e0 =>
          +ee = exact.eq(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, k), Ct.Packed(x), Ct.Celled(x, k, 1n), b, Fi.succ(x, n, hx, lx, m, w, vs), Fi.label(x, n, hx, lx, m, w, vs, k, uk), Fi.packed(x, n, hx, lx, m, w, v), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n, {==}),
            (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), sy) : {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 1n))) == b : Bool}; Ae.succ.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))))
          %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
          Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), Tg.Count(1n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==}),
        +d0 => +e0 => (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), sy) : {Ct.Bare(x, _) == b : Bool}; Ae.succ.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))),
        +q => +hq => +dq => +eq => (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), sy) : {Ct.Celled(x, _, 1n+q) == b : Bool}; Ae.succ.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq))),
        +q => +hq => +dq => +eq => Ae.succ.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.wnil{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w); +vs = Ct.seen(x, v)
      exact.sp(Nat.is_eq(0n, i), Nt.Special.wnil{}, 0n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, {==}, e,
        +uk => +e0 =>
          +ee = exact.eq(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, k), Ct.Packed(x), Ct.Bare(x, k), b, Fi.wnil(x, n, hx, lx, m, w, vs), Fi.label(x, n, hx, lx, m, w, vs, k, uk), Fi.packed(x, n, hx, lx, m, w, v), Fi.bare(x, n, hx, lx, m, w, v, k, uk),
            (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), sy) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Bare(x, _))) == b : Bool}; Ae.wnil.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))))
          %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
          Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2320, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0))))}, st}, hx, lx, r, {==}, {==}),
        +d0 => +e0 => (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), sy) : {Ct.Bare(x, _) == b : Bool}; Ae.wnil.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))),
        +q => +hq => +dq => +eq => (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), sy) : {Ct.Celled(x, _, 1n+q) == b : Bool}; Ae.wnil.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq))),
        +q => +hq => +dq => +eq => Ae.wnil.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.wcon{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w); +vs = Ct.seen(x, v)
      exact.sp(Nat.is_eq(2n, i), Nt.Special.wcon{}, 2n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, {==}, e,
        +uk => +e0 =>
          +ee = exact.eq(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, k), Ct.Packed(x), Ct.Celled(x, k, 2n), b, Fi.wcon(x, n, hx, lx, m, w, vs), Fi.label(x, n, hx, lx, m, w, vs, k, uk), Fi.packed(x, n, hx, lx, m, w, v), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 2n, {==}),
            (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), sy) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 2n))) == b : Bool}; Ae.wcon.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.exact{_, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))))
          %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
          Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 19}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), Tg.Count(2n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==}),
        +d0 => +e0 => (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), sy) : {Ct.Bare(x, _) == b : Bool}; Ae.wcon.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))),
        +q => +hq => +dq => +eq => (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), sy) : {Ct.Celled(x, _, 1n+q) == b : Bool}; Ae.wcon.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq))),
        +q => +hq => +dq => +eq => Ae.wcon.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.u32{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w); +vs = Ct.seen(x, v)
      exact.sp(Nat.is_eq(1n, i), Nt.Special.u32{}, 1n, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, {==}, e,
        +uk => +e0 =>
          +ee = exact.eq(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k)), U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, k), Ct.Packed(x), Ct.Celled(x, k, 1n), b, Fi.u32(x, n, hx, lx, m, w, vs), Fi.label(x, n, hx, lx, m, w, vs, k, uk), Fi.packed(x, n, hx, lx, m, w, v), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n, {==}),
            (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), sy) : {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 1n))) == b : Bool}; Ae.u32.same(x, y, b, n, ok, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))))
          %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
          Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 17}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), Tg.Count(1n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==}),
        +d0 => +e0 => (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), sy) : {Ct.Bare(x, _) == b : Bool}; Ae.u32.zero(x, y, b, n, ok, d0, (%sy : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e0))),
        +q => +hq => +dq => +eq => (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), sy) : {Ct.Celled(x, _, 1n+q) == b : Bool}; Ae.u32.some(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq))),
        +q => +hq => +dq => +eq => Ae.u32.many(x, y, b, n, ok, q, hq, dq, (%sy : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; eq)))
    case Nt.Special.none{} sy g0:
      +n = Pc.Pl.n(p); +ok = Se.Whole.ok(n, x, hx, lx, w)
      exact.cell(i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, g0, e,
        +e0 => Ae.none.zero(x, y, b, n, ok, k, sy, e0),
        +q => +hq => +eq => Ae.none.some(x, y, b, n, ok, k, sy, q, hq, eq),
        +q => +hq => +eq => Ae.none.many(x, y, b, n, ok, k, sy, q, hq, eq))
