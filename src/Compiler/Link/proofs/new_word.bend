# Link: the word of a new cell
# ============================
#
# made: the code Em.New.put pushes the pointer to the new cell.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./ops_tag.bend as Ot
import ./does.bend as Do
import ./ends.bend as En
import ./new_args.bend as Ar
import ./new_flag.bend as Nl
import ./new_ptr.bend as Np

# The pointer, with its flag
# --------------------------

def or.flag(+t: Nt.Cell, b: Bool, +h: Nat, +n: Nu.Nums, +md: Nu.Made(n), +held: Re.Held(n, t)) -> {U32.or(Re.Hi(n, Nt.Wd.ptr{t, False{}, h}), Nl.Flag(b)) == Re.Hi(n, Nt.Wd.ptr{t, b, h}) : U32}:
  match b:
    case True{}:
      Ot.cell.data(t, False{}, h, n, md, held)
    case False{}:
      H.u32.or.zero(Re.Hi(n, Nt.Wd.ptr{t, False{}, h}))

def or.low(+t: Nt.Cell, +b: Bool, +h: Nat, +n: Nu.Nums) -> {U32.or(Re.Lw(n, Nt.Wd.ptr{t, False{}, h}), 0) == Re.Lw(n, Nt.Wd.ptr{t, b, h}) : U32}:
  Equal.trans(U32, U32.or(Re.Lw(n, Nt.Wd.ptr{t, False{}, h}), 0), Re.Lw(n, Nt.Wd.ptr{t, False{}, h}), Re.Lw(n, Nt.Wd.ptr{t, b, h}), H.u32.or.zero(Re.Lw(n, Nt.Wd.ptr{t, False{}, h})),
    Equal.trans(U32, Re.Lw(n, Nt.Wd.ptr{t, False{}, h}), Op.Al(h), Re.Lw(n, Nt.Wd.ptr{t, b, h}), Ot.cell.lo(t, False{}, h, n), Equal.sym(U32, Re.Lw(n, Nt.Wd.ptr{t, b, h}), Op.Al(h), Ot.cell.lo(t, b, h, n))))

# a run finds the flag b: fs is the code that does
def part(+t: Nt.Cell, +b: Bool, +i: Nat, +fs: Pc.Is(), +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +f: {N.fits(32n, Q.times2(3n, Nat.add(i, a))) == True{} : Bool}, +md: Nu.Made(n), +held: Re.Held(n, t), q: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, fs, Con{Fg.El.w{16, 0}, st2}, h2, l2, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, st2})) ->
  Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(t, False{}, Ar.Off(i), Em.Put.add(Em.I64(16, 0, fs)))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, b, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st}):
  +p = {Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks} : Pc.Pl}
  +su = {Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, False{}, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, False{}, Nat.add(i, a)})}, st} : Pc.Els()}
  Pc.then(p, Em.Put.get(j, Em.Ptr.put(t, False{}, Ar.Off(i), Em.Put.add(Em.I64(16, 0, fs)))), st, h, l, Em.I64(16, 0, fs), su, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, b, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st}, Np.pointer(t, False{}, p, j, i, a, Em.I64(16, 0, fs), st, h, l, rd, at, ap, f), h2 => l2 =>
    Pc.then(p, Em.I64(16, 0, fs), su, h2, l2, fs, Con{Fg.El.w{16, 0}, su}, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, b, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st}, Pc.frag(p, Em.I64(16, 0, fs), fs, [Fg.Fr.as{C.As.i64{16, 0}}], su, h2, l2, Con{Fg.El.w{16, 0}, su}, h2, l2, rd, {==}, {==}), h3 => l3 =>
      Pc.then(p, fs, Con{Fg.El.w{16, 0}, su}, h3, l3, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, b, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st}, q(su, h3, l3), h4 => l4 =>
        (%or.flag(t, b, Nat.add(i, a), n, md, held) : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{_, Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st});
         %or.low(t, b, Nat.add(i, a), n) : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{U32.or(Re.Hi(n, Nt.Wd.ptr{t, False{}, Nat.add(i, a)}), Nl.Flag(b)), _}, st});
         Pc.frag(p, Em.Put.or(ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, Con{Fg.El.w{U32.or(Re.Hi(n, Nt.Wd.ptr{t, False{}, Nat.add(i, a)}), Nl.Flag(b)), U32.or(Re.Lw(n, Nt.Wd.ptr{t, False{}, Nat.add(i, a)}), 0)}, st}, h4, l4, rd, {==}, {==})
         : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{t, b, Nat.add(i, a)}), Re.Lw(n, Nt.Wd.ptr{t, b, Nat.add(i, a)})}, st})))))
