# Link: the word of a new cell
# ============================
#
# made: the code Em.New.put pushes the pointer to the new cell.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./ops_tag.bend as Ot
import ./does.bend as Do
import ./ends.bend as En
import ../../../../Book/impl.bend as Bk
import ./new_mem.bend as Nm
import ./new_args.bend as Ar
import ./new_flag.bend as Nl
import ./new_known.bend as Nk
import ./new_seen.bend as Ns
import ./new_flags.bend as Nf
import ./new_ptr.bend as Np

# The pointer, with its flag
# --------------------------

def or.flag(+t: Nt.Cell, b: Bool, +h: Nat, +n: Nu.Nums, +md: Nu.Made(n), +held: Re.Held(n, t)) -> {U32.or(Re.Hi(n, Nt.Wd.ptr{t, False{}, h, True{}}), Nl.Flag(b)) == Re.Hi(n, Nt.Wd.ptr{t, b, h, True{}}) : U32}:
  match b:
    case True{}:
      Ot.cell.data(t, False{}, h, True{}, n, md, held)
    case False{}:
      H.u32.or.zero(Re.Hi(n, Nt.Wd.ptr{t, False{}, h, True{}}))

def or.low(+t: Nt.Cell, +b: Bool, +h: Nat, +n: Nu.Nums) -> {U32.or(Re.Lw(n, Nt.Wd.ptr{t, False{}, h, True{}}), 0) == Re.Lw(n, Nt.Wd.ptr{t, b, h, True{}}) : U32}:
  Equal.trans(U32, U32.or(Re.Lw(n, Nt.Wd.ptr{t, False{}, h, True{}}), 0), Re.Lw(n, Nt.Wd.ptr{t, False{}, h, True{}}), Re.Lw(n, Nt.Wd.ptr{t, b, h, True{}}), H.u32.or.zero(Re.Lw(n, Nt.Wd.ptr{t, False{}, h, True{}})),
    Equal.trans(U32, Re.Lw(n, Nt.Wd.ptr{t, False{}, h, True{}}), Op.Al(h), Re.Lw(n, Nt.Wd.ptr{t, b, h, True{}}), Ot.cell.lo(t, False{}, h, True{}, n), Equal.sym(U32, Re.Lw(n, Nt.Wd.ptr{t, b, h, True{}}), Op.Al(h), Ot.cell.lo(t, b, h, True{}, n))))

# a run finds the flag b: fs is the code that does
def part(+y: Nt.Cell, +b: Bool, +i: Nat, +fs: Pc.Is(), +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +f: {N.fits(32n, Q.times2(3n, Nat.add(i, a))) == True{} : Bool}, +md: Nu.Made(n), +held: Re.Held(n, y), q: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, fs, Con{Fg.El.w{16, 0}, st2}, h2, l2, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, st2})) ->
  Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(Em.I64(16, 0, fs)))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st}):
  +p = {Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks} : Pc.Pl}
  +su = {Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}})}, st} : Pc.Els()}
  Pc.then(p, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(Em.I64(16, 0, fs)))), st, h, l, Em.I64(16, 0, fs), su, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st}, Np.pointer(y, False{}, p, j, i, a, Em.I64(16, 0, fs), st, h, l, rd, at, ap, f), h2 => l2 =>
    Pc.then(p, Em.I64(16, 0, fs), su, h2, l2, fs, Con{Fg.El.w{16, 0}, su}, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st}, Pc.frag(p, Em.I64(16, 0, fs), fs, [Fg.Fr.as{C.As.i64{16, 0}}], su, h2, l2, Con{Fg.El.w{16, 0}, su}, h2, l2, rd, {==}, {==}), h3 => l3 =>
      Pc.then(p, fs, Con{Fg.El.w{16, 0}, su}, h3, l3, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st}, q(su, h3, l3), h4 => l4 =>
        (%or.flag(y, b, Nat.add(i, a), n, md, held) : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{_, Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st});
         %or.low(y, b, Nat.add(i, a), n) : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{U32.or(Re.Hi(n, Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}}), Nl.Flag(b)), _}, st});
         Pc.frag(p, Em.Put.or(ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, Con{Fg.El.w{U32.or(Re.Hi(n, Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}}), Nl.Flag(b)), U32.or(Re.Lw(n, Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}}), 0)}, st}, h4, l4, rd, {==}, {==})
         : Pc.Runs(p, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, su}, h4, l4, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, b, Nat.add(i, a), True{}})}, st})))))

# What Emit knows
# ---------------

def is_cons(ws: Sa.Wds()) -> Bool:
  match ws:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

def cons.nil(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Sa.Wds()>, -X: Data, e: {Nt.Wds.cons(a, b) == Some{Nil{}} : Maybe<&2, Sa.Wds()>}) -> X:
  match a b:
    case Some{+x} Some{+xs}:
      K.ft(X, Equal.cong(Sa.Wds(), Bool, l => is_cons(l), Con{x, xs}, Nil{}, K.some.inj(Sa.Wds(), Con{x, xs}, Nil{}, e)))
    case Some{+x} None{}:
      K.none.some(Sa.Wds(), X, Nil{}, e)
    case None{} +b0:
      K.none.some(Sa.Wds(), X, Nil{}, e)

def seen.yes(y: Nt.Cell, es: List<&2, Nt.Exp>, us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {Nk.is_yes(Em.Cell.seen(y, es)) == True{} : Bool}) -> {Nt.Cell.is_data(y, us) == True{} : Bool}:
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      match es us:
        case Con{+e, +er} Con{+w, +ur}:
          Nk.yes.all(er, ur, ws, m, gs, pages, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)), h)
        case Con{+e, +er} Nil{}:
          cons.nil(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), {Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{}) == True{} : Bool}, eu)
        case Nil{} +us0:
          %K.some.inj(Sa.Wds(), Nil{}, us0, eu) : {Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, _) == True{} : Bool}
          {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.con{}:
      K.ff({False{} == True{} : Bool}, h)
    case Nt.Cell.fun{}:
      K.ff({False{} == True{} : Bool}, h)
    case Nt.Cell.exp{}:
      K.ff({False{} == True{} : Bool}, h)
    case Nt.Cell.frame{}:
      K.ff({False{} == True{} : Bool}, h)

def seen.no(y: Nt.Cell, es: List<&2, Nt.Exp>, us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: {Nk.is_no(Em.Cell.seen(y, es)) == True{} : Bool}) -> {Nt.Cell.is_data(y, us) == False{} : Bool}:
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      Nk.no.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      match es us:
        case Con{+e, +er} Con{+w, +ur}:
          Nk.no.all(er, ur, ws, m, gs, pages, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)), h)
        case Con{+e, +er} Nil{}:
          cons.nil(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), {Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{}) == False{} : Bool}, eu)
        case Nil{} +us0:
          %K.some.inj(Sa.Wds(), Nil{}, us0, eu) : {Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, _) == False{} : Bool}
          Equal.sym(Bool, False{}, True{}, h)
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Nk.no.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Nk.no.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

# What the words of a cell are
# ----------------------------

def fits.ctor(us: Sa.Wds(), -k: List<&2, Word(8n)>, -m0: Nat, -k1: Nat, h: {Nt.Cell.fits(Nt.Cell.ctor{k, m0}, k1, us) == True{} : Bool}) -> {(Nat.is_eq(m0, k1) && Nat.is_lt(0n, k1) && Nat.is_lt(k1, 16n) && Nt.Wd.all_flagged(us)) == True{} : Bool}:
  match us:
    case Nil{}:
      h
    case Con{Nt.Wd.ptr{+t0, +d0, +a0, +uw847}, +rest}:
      h
    case Con{Nt.Wd.ctor{+k2}, +rest}:
      h
    case Con{Nt.Wd.odd{+k2}, +rest}:
      h
    case Con{Nt.Wd.lab{+k2}, +rest}:
      h
    case Con{Nt.Wd.rfl{}, +rest}:
      h
    case Con{Nt.Wd.opq{}, +rest}:
      h
    case Con{Nt.Wd.nil{}, +rest}:
      h
    case Con{Nt.Wd.nat{+c}, +rest}:
      h
    case Con{Nt.Wd.word{+c, +x0}, +rest}:
      h
    case Con{Nt.Wd.u32{+x0}, +rest}:
      h
    case Con{Nt.Wd.fun{+f}, +rest}:
      h
    case Con{Nt.Wd.exp{+f}, +rest}:
      h
    case Con{Nt.Wd.none{}, +rest}:
      h
    case Con{Nt.Wd.hdr{+c0, +f}, +rest}:
      h
    case Con{Nt.Wd.fwd{+a}, +rest}:
      h
    case Con{Nt.Wd.adr{+a}, +rest}:
      h
    case Con{Nt.Wd.num{+c}, +rest}:
      h
    case Con{Nt.Wd.slot{+a, +c}, +rest}:
      h
    case Con{Nt.Wd.raw{+bs}, +rest}:
      h
    case Con{Nt.Wd.flat{_, _}, +rest}:
      h
    case Con{Nt.Wd.arr{_, _, _, _}, +rest}:
      h

def fits.q1(us: Sa.Wds(), -k1: Nat, h: {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, k1, us) == True{} : Bool}) -> {(Nat.is_eq(k1, 2n) && Nt.Wd.all_flagged(us)) == True{} : Bool}:
  match us:
    case Nil{}:
      h
    case Con{Nt.Wd.ptr{+t0, +d0, +a0, +uw848}, +rest}:
      h
    case Con{Nt.Wd.ctor{+k2}, +rest}:
      h
    case Con{Nt.Wd.odd{+k2}, +rest}:
      h
    case Con{Nt.Wd.lab{+k2}, +rest}:
      h
    case Con{Nt.Wd.rfl{}, +rest}:
      h
    case Con{Nt.Wd.opq{}, +rest}:
      h
    case Con{Nt.Wd.nil{}, +rest}:
      h
    case Con{Nt.Wd.nat{+c}, +rest}:
      h
    case Con{Nt.Wd.word{+c, +x0}, +rest}:
      h
    case Con{Nt.Wd.u32{+x0}, +rest}:
      h
    case Con{Nt.Wd.fun{+f}, +rest}:
      h
    case Con{Nt.Wd.exp{+f}, +rest}:
      h
    case Con{Nt.Wd.none{}, +rest}:
      h
    case Con{Nt.Wd.hdr{+c0, +f}, +rest}:
      h
    case Con{Nt.Wd.fwd{+a}, +rest}:
      h
    case Con{Nt.Wd.adr{+a}, +rest}:
      h
    case Con{Nt.Wd.num{+c}, +rest}:
      h
    case Con{Nt.Wd.slot{+a, +c}, +rest}:
      h
    case Con{Nt.Wd.raw{+bs}, +rest}:
      h
    case Con{Nt.Wd.flat{_, _}, +rest}:
      h
    case Con{Nt.Wd.arr{_, _, _, _}, +rest}:
      h

def fits.q2(us: Sa.Wds(), -k1: Nat, h: {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, k1, us) == True{} : Bool}) -> {(Nat.is_eq(k1, 2n) && Nt.Wd.all_flagged(us)) == True{} : Bool}:
  match us:
    case Nil{}:
      h
    case Con{Nt.Wd.ptr{+t0, +d0, +a0, +uw849}, +rest}:
      h
    case Con{Nt.Wd.ctor{+k2}, +rest}:
      h
    case Con{Nt.Wd.odd{+k2}, +rest}:
      h
    case Con{Nt.Wd.lab{+k2}, +rest}:
      h
    case Con{Nt.Wd.rfl{}, +rest}:
      h
    case Con{Nt.Wd.opq{}, +rest}:
      h
    case Con{Nt.Wd.nil{}, +rest}:
      h
    case Con{Nt.Wd.nat{+c}, +rest}:
      h
    case Con{Nt.Wd.word{+c, +x0}, +rest}:
      h
    case Con{Nt.Wd.u32{+x0}, +rest}:
      h
    case Con{Nt.Wd.fun{+f}, +rest}:
      h
    case Con{Nt.Wd.exp{+f}, +rest}:
      h
    case Con{Nt.Wd.none{}, +rest}:
      h
    case Con{Nt.Wd.hdr{+c0, +f}, +rest}:
      h
    case Con{Nt.Wd.fwd{+a}, +rest}:
      h
    case Con{Nt.Wd.adr{+a}, +rest}:
      h
    case Con{Nt.Wd.num{+c}, +rest}:
      h
    case Con{Nt.Wd.slot{+a, +c}, +rest}:
      h
    case Con{Nt.Wd.raw{+bs}, +rest}:
      h
    case Con{Nt.Wd.flat{_, _}, +rest}:
      h
    case Con{Nt.Wd.arr{_, _, _, _}, +rest}:
      h

def fits.q0(w: Nt.Wd, -rest: Sa.Wds(), -k1: Nat, h: {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, k1, Con{w, rest}) == True{} : Bool}) -> {(Nat.is_eq(k1, 2n) && Nt.Wd.all_flagged(rest)) == True{} : Bool}:
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +uw850}:
      h
    case Nt.Wd.ctor{+k}:
      h
    case Nt.Wd.odd{+k}:
      h
    case Nt.Wd.lab{+k}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{+c}:
      h
    case Nt.Wd.word{+c, +x0}:
      h
    case Nt.Wd.u32{+x0}:
      h
    case Nt.Wd.fun{+f}:
      h
    case Nt.Wd.exp{+f}:
      h
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{+c0, +f}:
      h
    case Nt.Wd.fwd{+a}:
      h
    case Nt.Wd.adr{+a}:
      h
    case Nt.Wd.num{+c}:
      h
    case Nt.Wd.slot{+a, +c}:
      h
    case Nt.Wd.raw{+bs}:
      h
    case Nt.Wd.flat{_, _}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h

def flag.q0(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +qs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, Sa.Len(us), us) == True{} : Bool}, +nn: {Nk.is_no(Em.Cell.seen(Nt.Cell.pair{Bk.Quan.Q0{}}, es)) == False{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      Pc.none(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, qs, Con{Fg.El.w{16, 0}, st}, h, l)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, fit2) = fit
      (_, sd2) = sd
      %Equal.sym(U32, U32.add(Ar.Off(i), 8), Ar.Off(1n+i), Ar.off.next(i)) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, _, qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Wd.all_data(ur)), 0}, st})
      Nf.flags(er, ur, xr, True{}, 1n+i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit2, sd2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), bd), K.and.r(Nat.is_eq(1n+Sa.Len(ur), 2n), Nt.Wd.all_flagged(ur), fits.q0(w, ur, 1n+Sa.Len(ur), ft)), nn, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)))
    case Nil{} Nil{} Con{+x, +xr}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{})), 0}, st}), fit)
    case Nil{} Con{+w, +ur} +xs0:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{w, ur})), 0}, st}), fit)
    case Con{+e, +er} Nil{} +xs0:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{e, er}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Nil{})), 0}, st}), fit)
    case Con{+e, +er} Con{+w, +ur} Nil{}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{e, er}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{w, ur})), 0}, st}), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.u{+x}, +xr}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{e, er}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{w, ur})), 0}, st}), fit)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.t{+x}, +xr}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{e, er}, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, Con{w, ur})), 0}, st}), fit)

# the code finds the flag of the cell, when Emit does not know it
def flag(y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +xs: Pc.Els(), +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +qs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +nn: {Nk.is_no(Em.Cell.seen(y, es)) == False{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}):
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(m0, Sa.Len(us)) && Nat.is_lt(0n, Sa.Len(us)) && Nat.is_lt(Sa.Len(us), 16n), Nt.Wd.all_flagged(us), fits.ctor(us, k, m0, Sa.Len(us), ft)), nn, eu)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      flag.q0(es, us, xs, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, ft, nn, eu)
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(Sa.Len(us), 2n), Nt.Wd.all_flagged(us), fits.q1(us, Sa.Len(us), ft)), nn, eu)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(Sa.Len(us), 2n), Nt.Wd.all_flagged(us), fits.q2(us, Sa.Len(us), ft)), nn, eu)
    case Nt.Cell.con{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.con{}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.con{}, us)), 0}, st}), nn)
    case Nt.Cell.fun{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.fun{}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.fun{}, us)), 0}, st}), nn)
    case Nt.Cell.exp{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.exp{}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.exp{}, us)), 0}, st}), nn)
    case Nt.Cell.frame{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.frame{}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.frame{}, us)), 0}, st}), nn)

# the code Em.New.put. k: what Emit knows of the flag
def made(k: Em.Known, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +xs: Pc.Els(), +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), +f: {N.fits(32n, Q.times2(3n, Nat.add(i, a))) == True{} : Bool}, fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +held: Re.Held(n, y), +ek: {Em.Cell.seen(y, es) == k : Em.Known}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.New.put(k, y, es, j, Ar.Off(i), ps), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, st}):
  match k:
    case Em.Known.no{}:
      %Equal.sym(Bool, Nt.Cell.is_data(y, us), False{}, seen.no(y, es, us, ws, m, gs, pages, eu, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), Em.Known.no{}, ek) : {Nk.is_no(_) == True{} : Bool}; {==} : {Nk.is_no(Em.Cell.seen(y, es)) == True{} : Bool}))) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}})}, st})
      Np.pointer(y, False{}, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, j, i, a, ps, st, h, l, rd, at, ap, f)
    case Em.Known.yes{}:
      %Equal.sym(Bool, Nt.Cell.is_data(y, us), True{}, seen.yes(y, es, us, ws, m, gs, pages, eu, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), Em.Known.yes{}, ek) : {Nk.is_yes(_) == True{} : Bool}; {==} : {Nk.is_yes(Em.Cell.seen(y, es)) == True{} : Bool}))) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, True{}, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}})}, st})
      Np.pointer(y, True{}, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, j, i, a, ps, st, h, l, rd, at, ap, f)
    case Em.Known.part{}:
      part(y, Nt.Cell.is_data(y, us), i, Em.Flags.of(y, es, j, Ar.Off(i), Em.Put.or(ps)), a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, ps, st, h, l, rd, at, ap, f, md, held, st2 => h2 => l2 => flag(y, es, us, xs, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Put.or(ps), st2, h2, l2, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, ft, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), Em.Known.part{}, ek) : {Nk.is_no(_) == False{} : Bool}; {==} : {Nk.is_no(Em.Cell.seen(y, es)) == False{} : Bool}), eu))
