# Link: the code that writes the words of a new cell
# ==================================================
#
# stores: the code Em.Stores.put writes the words that are on the stack, the last one first.

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./does.bend as Do
import ./moves.bend as Mo
import ./ends.bend as En
import ./new_mem.bend as Nm
import ./new_args.bend as Ar

def same(mem: Ms.Two) -> {Ms.Two.with(mem, Ms.Two.b(mem)) == mem : Ms.Two}:
  match mem:
    case Ms.Two{_, _, _}:
      {==}

# the code Em.Stores.put writes the words at the address a + i
def stores(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +few: A.Few(pages), fit: Nm.Fit(n, es, us, xs), +b: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}) -> R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, Ar.Off(i), ps), Ar.Pairs(xs, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(es, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      %Equal.sym(Ms.Two, Ms.Two.with(mem, Ms.Two.b(mem)), mem, same(mem)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, _, oks)), Mo.Cost(ps, n, z), Mo.Cost(ps, n, z))
      R.here(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(ps, n, z))
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, fit2) = fit
      +has = {(%K.add.comm(i, a) : A.Has(pages, _); Nm.bound.has(Sa.Len(ur), i, a, pages, b) : A.Has(pages, Nat.add(a, i))) : A.Has(pages, Nat.add(a, i))}
      %Equal.sym(U32, U32.add(Ar.Off(i), 8), Ar.Off(1n+i), Ar.off.next(i)) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(er, _, Con{Em.Instr.store{Ar.Off(i)}, ps}), Ar.Pairs(xr, Ar.Off(a), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Con{Fg.El.w{hi, lo}, xr}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(er, _, Con{Em.Instr.store{Ar.Off(i)}, ps}), n, z), Mo.Cost(ps, n, z))
      R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(er, Ar.Off(1n+i), Con{Em.Instr.store{Ar.Off(i)}, ps}), Ar.Pairs(xr, Ar.Off(a), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store{Ar.Off(i)}, ps}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xr, a, 1n+i, Ms.Two.b(mem))), oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Con{Fg.El.w{hi, lo}, xr}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(er, Ar.Off(1n+i), Con{Em.Instr.store{Ar.Off(i)}, ps}), n, z), Mo.Cost(Con{Em.Instr.store{Ar.Off(i)}, ps}, n, z), Mo.Cost(ps, n, z),
        stores(er, ur, xr, a, 1n+i, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Con{Em.Instr.store{Ar.Off(i)}, ps}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}, few, fit2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b)),
        Mo.store32(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, o, gl, pages, Ms.Two.with(mem, Nm.Store(xr, a, 1n+i, Ms.Two.b(mem))), oks, a, i, hi, lo, ps, st, few, has))
    case Nil{} Nil{} Con{+x, +xr}:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Nil{}, Ar.Off(i), ps), Ar.Pairs(Con{x, xr}, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Con{x, xr}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Nil{}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
    case Nil{} Con{+w, +ur} +xs0:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Nil{}, Ar.Off(i), ps), Ar.Pairs(xs0, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xs0, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Nil{}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
    case Con{+e, +er} Nil{} +xs0:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Con{e, er}, Ar.Off(i), ps), Ar.Pairs(xs0, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xs0, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Con{e, er}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
    case Con{+e, +er} Con{+w, +ur} Nil{}:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Con{e, er}, Ar.Off(i), ps), Ar.Pairs(Nil{}, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Nil{}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Con{e, er}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.u{+x}, +xr}:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Con{e, er}, Ar.Off(i), ps), Ar.Pairs(Con{Fg.El.u{x}, xr}, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Con{Fg.El.u{x}, xr}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Con{e, er}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.t{+x}, +xr}:
      K.ff(R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(Con{e, er}, Ar.Off(i), ps), Ar.Pairs(Con{Fg.El.t{x}, xr}, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(Con{Fg.El.t{x}, xr}, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(Con{e, er}, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z)), fit)
