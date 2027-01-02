# Link: the code that writes the words of a new cell
# ==================================================
#
# stores: the code Em.Stores.put writes the words that are on the stack, the last one first.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Wasm/shared/shared/syntax.bend as Sy

# the code Em.Stores.put writes the words at the address a + i
def Goes.Pos(-fx: Ex.Wasm.Fixed, -bs: List<&2, Ex.Wasm.Label>, -callers: List<&2, Ex.Wasm.Frame>, -cs: List<&2, Nat>, -n: Nu.Nums, -es: List<&2, Nt.Exp>, -i: Nat, -ps: List<&2, Em.Instr>, -xs: Pc.Els(), -a: Nat, -st: Pc.Els(), -base: Pc.Values(), -ls: Pc.Values(), -t: U32, -h: U32, -l: U32, -o: Ms.Out, -gl: List<&2, Sy.Wasm.Value>, -pages: Nat, -mem: Ms.Two, -oks: List<&2, Bool>, -z: Nat) -> Data:
  R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, Ar.Off(i), ps), Ar.Pairs(xs, Ar.Off(a), st), base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(es, Ar.Off(i), ps), n, z), Mo.Cost(ps, n, z))

def stores(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +a: Nat, +i: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +few: A.Few(pages), fit: Nm.Fit(n, es, us, xs), +b: Sa.Yes.words(us, i, a, pages)) -> Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      -t1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
      %Equal.sym(Ms.Two, Ms.Two.with(mem, Ms.Two.b(mem)), mem, {\{Ms.Two: _ => _ => _ => {==}; \{}} : @mem2: Ms.Two -> {Ms.Two.with(mem2, Ms.Two.b(mem2)) == mem2 : Ms.Two}}(mem)) : R.Goes(fx, t1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, _, oks)), Mo.Cost(ps, n, z), Mo.Cost(ps, n, z))
      R.here(fx, t1, Mo.Cost(ps, n, z))
    case Con{_, +er} Con{_, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, fit2) = fit
      +t6 = Ms.Two.with(mem, Nm.Store(xr, a, 1n+i, Ms.Two.b(mem)))
      -t5 = Ar.Pairs(xr, Ar.Off(a), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}})
      +t4: S.Env = S.Env{bs, 1n, callers, cs}
      -t3 = Mo.Pos(t4, n, ps, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks))
      +t2: Em.Instr = Em.Instr.store{Ar.Off(i)}
      +t7 = Em.Stores.put(er, Ar.Off(1n+i), Con{t2, ps})
      +has = {(%K.add.comm(i, a) : A.Has(pages, _); A1.lt.back(Sa.Len(ur), Nat.add(i, a), A.Pages.words(pages), b) : A.Has(pages, Nat.add(a, i))) : A.Has(pages, Nat.add(a, i))}
      %Equal.sym(U32, U32.add(Ar.Off(i), 8), Ar.Off(1n+i), Ar.off.next(i)) : R.Goes(fx, Mo.Pos(t4, n, Em.Stores.put(er, _, Con{t2, ps}), t5, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), t3, Mo.Cost(Em.Stores.put(er, _, Con{t2, ps}), n, z), Mo.Cost(ps, n, z))
      R.trans(fx, Mo.Pos(t4, n, t7, t5, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(t4, n, Con{t2, ps}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, t6, oks)), t3, Mo.Cost(t7, n, z), Mo.Cost(Con{t2, ps}, n, z), Mo.Cost(ps, n, z),
        stores(er, ur, xr, a, 1n+i, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Con{t2, ps}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Ar.Off(a)}, st}}, few, fit2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), b)),
        Mo.store32(fx, t4, n, z, base, ls, t, h, l, o, gl, pages, t6, oks, a, i, hi, lo, ps, st, few, has))
    case Nil{} Nil{} Con{_, _}:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
    case Nil{} Con{_, _} +xs0:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs0, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
    case Con{_, _} Nil{} +xs0:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs0, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
    case Con{_, _} Con{_, _} Nil{}:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
    case Con{_, _} Con{_, _} Con{Fg.El.u{_}, _}:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
    case Con{_, _} Con{_, _} Con{Fg.El.t{_}, _}:
      K.ff(Goes.Pos(fx, bs, callers, cs, n, es, i, ps, xs, a, st, base, ls, t, h, l, o, gl, pages, mem, oks, z), fit)
