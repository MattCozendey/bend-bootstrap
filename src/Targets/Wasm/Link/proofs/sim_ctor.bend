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
import ../../../../Shared/proofs/u32.bend as U321

# The words of the tests
# ----------------------

def vis.ctor(x: Nt.Wd, -k: Tb.Key(), -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_seen(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def vis.count(x: Nt.Wd, -k: Tb.Key(), -i: Nat, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def vis.exact(x: Nt.Wd, -k: Tb.Key(), -i: Nat, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

# The label
# ---------

def ctor.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.zero() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.zero{}, x), Fi.zero(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(Nt.Special.zero{}, x), _) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, _)) == b : Bool};
      Ac.ctor.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.ctor{Nt.Name.zero()}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}) : {Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)))}, st}, hx, lx, r, {==}, {==})

def ctor.succ(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.succ() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Ct.Next(hx, lx), Ct.Is(Nt.Special.succ{}, x), Fi.succ(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(Nt.Special.succ{}, x), _) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, _)) == b : Bool};
      Ac.ctor.succ(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.ctor{Nt.Name.succ()}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}) : {Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)))}, st}, hx, lx, r, {==}, {==})

def ctor.wnil(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.wnil{}, x), Fi.wnil(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(Nt.Special.wnil{}, x), _) == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, _)) == b : Bool};
      Ac.ctor.wnil(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wnil()}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}) : {Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2320, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)))}, st}, hx, lx, r, {==}, {==})

def ctor.wcon(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Ra.Range(U32.shrn(hx, 7n), 19, 32), Ct.Is(Nt.Special.wcon{}, x), Fi.wcon(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(Nt.Special.wcon{}, x), _) == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, _)) == b : Bool};
      Ac.ctor.wcon(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wcon()}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}) : {Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 19}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)))}, st}, hx, lx, r, {==}, {==})

def ctor.u32(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.u32() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), 17), Ct.Is(Nt.Special.u32{}, x), Fi.u32(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(Nt.Special.u32{}, x), _) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, _)) == b : Bool};
      Ac.ctor.u32(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.ctor{_}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.ctor{Nt.Name.u32()}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}) : {Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 17}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)))}, st}, hx, lx, r, {==}, {==})

def ctor.none(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      Ac.none(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, e) : {U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)) == b : Bool}) : {U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))}, st}, h, l, r, {==}, {==})

# How many fields
# ---------------

def count.none.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count(0n, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {_ == b : Bool};
      An.none.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, e) : {U32.is_eq(U32.and(hx, 63), 16) == b : Bool}) : {U32.is_eq(U32.and(hx, 63), 16) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.count(0n, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count(0n, ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.and(hx, 63), 16)}, st}, h, l, r, {==}, {==})

def count.none.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count.if(True{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {_ == b : Bool};
      An.none.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq, e) : {U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)) == b : Bool}) : {U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.count.if(True{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count.if(True{}, 1n+q, ps), ps, [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))}, st}, h, l, r, {==}, {==})

def count.none.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count.if(False{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      An.none.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq, e) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.count.if(False{}, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.count.if(False{}, 1n+q, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def count.zero.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.or(Ct.Packed(x), _) == b : Bool};
      An.zero.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.zero.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.zero.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.zero.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.zero.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def count.zero.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U321.Lt(hx, lx, 0, 0)) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.zero.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

def count.succ.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n)), Ct.Counts(x, 1n), Fi.counts(x, n, hx, lx, m, w, v, 1n, {==})) : {Bool.or(Ct.Packed(x), _) == b : Bool};
      An.succ.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.count{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool}) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n)))}, st}, hx, lx, r, {==}, {==})

def count.succ.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.succ.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.succ.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.succ.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def count.succ.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U321.Lt(hx, lx, 0, 0)) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.succ.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

def count.wnil.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.or(Ct.Packed(x), _) == b : Bool};
      An.wnil.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.wnil.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wnil.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.wnil.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wnil.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def count.wnil.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U321.Lt(hx, lx, 0, 0)) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wnil.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

def count.wcon.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.count{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.and(hx, 47), Tg.Count(2n))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(2n)), Ct.Counts(x, 2n), Fi.counts(x, n, hx, lx, m, w, v, 2n, {==})) : {Bool.or(Ct.Packed(x), _) == b : Bool};
      An.wcon.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.count{_, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(2n))) == b : Bool}) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(2n))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 2n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(2n)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(2n)))}, st}, hx, lx, r, {==}, {==})

def count.wcon.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wcon.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.wcon.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wcon.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def count.wcon.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U321.Lt(hx, lx, 0, 0)) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.wcon.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

def count.u32.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.count{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.or(_, U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n)), Ct.Counts(x, 1n), Fi.counts(x, n, hx, lx, m, w, v, 1n, {==})) : {Bool.or(Ct.Packed(x), _) == b : Bool};
      An.u32.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.count{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool}) : {Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.fields.if(True{}, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(U321.Lt(hx, lx, 8192, 0), U32.is_eq(U32.and(hx, 47), Tg.Count(1n)))}, st}, hx, lx, r, {==}, {==})

def count.u32.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 63), 16), Ct.Plain(x), Fi.plain(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.u32.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.count{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count(0n, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 63), 16))}, st}, hx, lx, r, {==}, {==})

def count.u32.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)), Ct.Counts(x, 1n+q), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, hq)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.u32.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q)))}, st}, hx, lx, r, {==}, {==})

def count.u32.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.count{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.not(_), U321.Lt(hx, lx, 0, 0)) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {Bool.and(Bool.not(Ct.Packed(x)), _) == b : Bool};
      An.u32.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.count{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}) : {Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(U321.Lt(hx, lx, 8192, 0)), U321.Lt(hx, lx, 0, 0))}, st}, hx, lx, r, {==}, {==})

# Both
# ----

def exact.none.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      Ae.none.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, e) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.none.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      Ae.none.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq, e) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.none.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.none.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), k, says, q, hq, e) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def exact.zero.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.zero() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.zero{}, x), Fi.zero(x, n, hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), _), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, k)), Bool.or(_, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Bare(x, _))) == b : Bool};
      Ae.zero.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool}) : {Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))))}, st}, hx, lx, r, {==}, {==})

def exact.zero.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Ct.Bare(x, _) == b : Bool};
      Ae.zero.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.zero.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Ct.Celled(x, _, 1n+q) == b : Bool};
      Ae.zero.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.zero.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.zero() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.zero.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def exact.succ.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.succ() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Ct.Next(hx, lx), Ct.Is(Nt.Special.succ{}, x), Fi.succ(x, n, hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), _), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, k)), Bool.or(_, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n, {==})) : {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 1n))) == b : Bool};
      Ae.succ.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.exact{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}) : {Bool.and(Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Ct.Next(hx, lx), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==})

def exact.succ.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Ct.Bare(x, _) == b : Bool};
      Ae.succ.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.succ.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Ct.Celled(x, _, 1n+q) == b : Bool};
      Ae.succ.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.succ.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.succ() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.succ.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def exact.wnil.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), Ct.Is(Nt.Special.wnil{}, x), Fi.wnil(x, n, hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), _), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, k)), Bool.or(_, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Bare(x, _))) == b : Bool};
      Ae.wnil.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool}) : {Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, 0n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2320, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0)), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))))}, st}, hx, lx, r, {==}, {==})

def exact.wnil.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Ct.Bare(x, _) == b : Bool};
      Ae.wnil.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.wnil.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Ct.Celled(x, _, 1n+q) == b : Bool};
      Ae.wnil.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.wnil.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Pg.Program.name.wnil() : Tb.Key()}, +d: {Nat.is_eq(0n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.wnil.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def exact.wcon.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.exact{k, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Ra.Range(U32.shrn(hx, 7n), 19, 32), Ct.Is(Nt.Special.wcon{}, x), Fi.wcon(x, n, hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), _), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, k)), Bool.or(_, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 2n), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 2n, {==})) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 2n))) == b : Bool};
      Ae.wcon.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.exact{_, 2n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}) : {Bool.and(Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, 2n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 19}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(Ra.Range(U32.shrn(hx, 7n), 19, 32), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(2n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==})

def exact.wcon.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Ct.Bare(x, _) == b : Bool};
      Ae.wcon.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.wcon.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Ct.Celled(x, _, 1n+q) == b : Bool};
      Ae.wcon.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.wcon.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Pg.Program.name.wcon() : Tb.Key()}, +d: {Nat.is_eq(2n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.wcon.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})

def exact.u32.same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.u32() : Tb.Key()}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), 17), Ct.Is(Nt.Special.u32{}, x), Fi.u32(x, n, hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k)), Ct.Lab(x, k), Fi.label(x, n, hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), _), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), Fi.packed(x, n, hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, k)), Bool.or(_, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n, {==})) : {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, _)), Bool.or(Ct.Packed(x), Ct.Celled(x, _, 1n))) == b : Bool};
      Ae.u32.same(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), (%says : {Nt.Test.run(Nt.Test.exact{_, 1n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}) : {Bool.and(Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, 1n, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 17}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(Pc.Pl.n(p), k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(Pc.Pl.n(p), k))), Bool.or(U321.Lt(hx, lx, 8192, 0), Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n))), U32.is_eq(U32.and(lx, 0), 0))))}, st}, hx, lx, r, {==}, {==})

def exact.u32.zero(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, k), Fi.bare(x, n, hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Ct.Bare(x, _) == b : Bool};
      Ae.u32.zero(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), d, (%says : {Nt.Test.run(Nt.Test.exact{_, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(0n, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell(0n, k, ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16)), U32.is_eq(lx, 0))}, st}, h, l, r, {==}, {==})

def exact.u32.some(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +q: Nat, +hq: {Nat.is_lt(q, 15n) == True{} : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)), Ct.Celled(x, k, 1n+q), Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, hq)) : {_ == b : Bool};
      %Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Ct.Celled(x, _, 1n+q) == b : Bool};
      Ae.u32.some(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}) : {Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(True{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))}, st}, h, l, r, {==}, {==})

def exact.u32.many(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +q: Nat, +hq: {Nat.is_lt(q, 15n) == False{} : Bool}, +says: {k == Nt.Name.u32() : Tb.Key()}, +d: {Nat.is_eq(1n, 1n+q) == False{} : Bool}, +e: {Nt.Test.run(Nt.Test.exact{k, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +ee = {(%Equal.sym(Bool, U321.Lt(hx, lx, 0, 0), False{}, Fi.never(hx, lx)) : {_ == b : Bool};
      Ae.u32.many(x, y, b, n, Se.Whole.ok(n, x, hx, lx, w), q, hq, d, (%says : {Nt.Test.run(Nt.Test.exact{_, 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>}; e : {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+q}, x, y) == Some{b} : Maybe<&2, Bool>})) : {U321.Lt(hx, lx, 0, 0) == b : Bool}) : {U321.Lt(hx, lx, 0, 0) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell.if(False{}, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 0, 0)}, st}, h, l, r, {==}, {==})
