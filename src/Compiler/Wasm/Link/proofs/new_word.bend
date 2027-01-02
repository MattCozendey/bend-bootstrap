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
import ../../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The pointer, with its flag
# --------------------------

# a run finds the flag b: fs is the code that does
def part(+y: Nt.Cell, +b: Bool, +i: Nat, +fs: Pc.Is(), +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: K.No(Nat.is_eq(U32.to_nat(t), U32.to_nat(j))), +f: K.Yes(N.fits(32n, Q.times2(3n, Nat.add(i, a)))), +md: Nu.Made(n), +held: Re.Held(n, y), q: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, fs, Con{Fg.El.w{16, 0}, st2}, h2, l2, Em.Put.or(ps), Con{Fg.El.w{Nl.Flag(b), 0}, st2})) ->
  Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(Em.I64(16, 0, fs)))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Te.ptr.of2(y, b, i, a)), Re.Lw(n, Te.ptr.of2(y, b, i, a))}, st}):
  +t5 = Em.I64(16, 0, fs)
  +t4: Fg.El = Fg.El.w{Nl.Flag(b), 0}
  -t3 = Re.Lw(n, Te.ptr.of2(y, b, i, a))
  -t2: Fg.El = Fg.El.w{Re.Hi(n, Te.ptr.of2(y, b, i, a)), t3}
  +t1: Nt.Wd = Nt.Wd.ptr{y, False{}, Nat.add(i, a), True{}}
  +p = {Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks} : Pc.Pl}
  +su = {Con{Fg.El.w{Re.Hi(n, t1), Re.Lw(n, t1)}, st} : Pc.Els()}
  Pc.then(p, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(t5))), st, h, l, t5, su, ps, Con{t2, st}, Np.pointer(y, False{}, p, j, i, a, t5, st, h, l, rd, at, ap, f), h2 => l2 =>
    Pc.then(p, t5, su, h2, l2, fs, Con{Fg.El.w{16, 0}, su}, ps, Con{t2, st}, Pc.frag(p, t5, fs, [Fg.Fr.as{C.As.i64{16, 0}}], su, h2, l2, Con{Fg.El.w{16, 0}, su}, h2, l2, rd, {==}, {==}), h3 => l3 =>
      Pc.then(p, fs, Con{Fg.El.w{16, 0}, su}, h3, l3, Em.Put.or(ps), Con{t4, su}, ps, Con{t2, st}, q(su, h3, l3), h4 => l4 =>
        (%By.bool(b, b2 => {U32.or(Re.Hi(n, t1), Nl.Flag(b2)) == Re.Hi(n, Te.ptr.of2(y, b2, i, a)) : U32}, Ot.cell.data(y, False{}, Nat.add(i, a), True{}, n, md, held), H.u32.or.zero(Re.Hi(n, t1))) : Pc.Runs(p, Em.Put.or(ps), Con{t4, su}, h4, l4, ps, Con{Fg.El.w{_, t3}, st});
         %Equal.trans(U32, U32.or(Re.Lw(n, t1), 0), Re.Lw(n, t1), t3, H.u32.or.zero(Re.Lw(n, t1)), (%Equal.sym(U32, t3, Op.Al(Nat.add(i, a)), Ot.cell.lo(y, b, Nat.add(i, a), True{}, n)) : {Re.Lw(n, t1) == _ : U32}; Ot.cell.lo(y, False{}, Nat.add(i, a), True{}, n))) : Pc.Runs(p, Em.Put.or(ps), Con{t4, su}, h4, l4, ps, Con{Fg.El.w{U32.or(Re.Hi(n, t1), Nl.Flag(b)), _}, st});
         Pc.frag(p, Em.Put.or(ps), ps, [Fg.as.bin()], Con{t4, su}, h4, l4, Con{Fg.El.w{U32.or(Re.Hi(n, t1), Nl.Flag(b)), U32.or(Re.Lw(n, t1), 0)}, st}, h4, l4, rd, {==}, {==})
         : Pc.Runs(p, Em.Put.or(ps), Con{t4, su}, h4, l4, ps, Con{t2, st})))))

def cons.nil(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Sa.Wds()>, -X: Data, e: {Nt.Wds.cons(a, b) == Some{Nil{}} : Maybe<&2, Sa.Wds()>}) -> X:
  match a b:
    case Some{+x} Some{+xs}:
      K.ft(X, Equal.cong(Sa.Wds(), Bool, l => {\{Con: _ => _ => True{}; \{Nil: False{}; \{}}} : @ws2: Sa.Wds() -> Bool}(l), Con{x, xs}, Nil{}, K.some.inj(Sa.Wds(), Con{x, xs}, Nil{}, e)))
    case Some{_} None{}:
      K.none.some(Sa.Wds(), X, Nil{}, e)
    case None{} +b0:
      K.none.some(Sa.Wds(), X, Nil{}, e)

def seen.yes(y: Nt.Cell, es: List<&2, Nt.Exp>, us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: K.Yes(Nk.is_yes(Em.Cell.seen(y, es)))) -> K.Yes(Nt.Cell.is_data(y, us)):
  match y:
    case Nt.Cell.ctor{_, _}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      match es us:
        case Con{+e, +er} Con{+w, +ur}:
          Nk.yes.all(er, ur, ws, m, gs, pages, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)), h)
        case Con{+e, +er} Nil{}:
          cons.nil(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), K.Yes(Nt.Cell.is_data(y, us)), eu)
        case Nil{} +us0:
          %K.some.inj(Sa.Wds(), es, us0, eu) : K.Yes(Nt.Cell.is_data(y, _))
          {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Nk.yes.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.con{}:
      K.ff(K.Yes(False{}), h)
    case Nt.Cell.fun{}:
      K.ff(K.Yes(False{}), h)
    case Nt.Cell.exp{}:
      K.ff(K.Yes(False{}), h)
    case Nt.Cell.frame{}:
      K.ff(K.Yes(False{}), h)

def seen.no(y: Nt.Cell, es: List<&2, Nt.Exp>, us: Sa.Wds(), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, h: K.Yes(Nk.is_no(Em.Cell.seen(y, es)))) -> K.No(Nt.Cell.is_data(y, us)):
  match y:
    case Nt.Cell.ctor{_, _}:
      Nk.no.all(es, us, ws, m, gs, pages, eu, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      match es us:
        case Con{+e, +er} Con{+w, +ur}:
          Nk.no.all(er, ur, ws, m, gs, pages, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)), h)
        case Con{+e, +er} Nil{}:
          cons.nil(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), K.No(Nt.Cell.is_data(y, us)), eu)
        case Nil{} +us0:
          %K.some.inj(Sa.Wds(), es, us0, eu) : K.No(Nt.Cell.is_data(y, _))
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

def fits.ctor(us: Sa.Wds(), -k: List<&2, Word(8n)>, -m0: Nat, -k1: Nat, h: K.Yes(Nt.Cell.fits(Nt.Cell.ctor{k, m0}, k1, us))) -> K.Yes((Nat.is_eq(m0, k1) && Nat.is_lt(0n, k1) && Nat.is_lt(k1, 16n) && Nt.Wd.all_flagged(us))):
  match us:
    case Nil{}:
      h
    case Con{Nt.Wd.ptr{_, _, _, _}, _}:
      h
    case Con{Nt.Wd.ctor{_}, _}:
      h
    case Con{Nt.Wd.odd{_}, _}:
      h
    case Con{Nt.Wd.lab{_}, _}:
      h
    case Con{Nt.Wd.rfl{}, _}:
      h
    case Con{Nt.Wd.opq{}, _}:
      h
    case Con{Nt.Wd.nil{}, _}:
      h
    case Con{Nt.Wd.nat{_}, _}:
      h
    case Con{Nt.Wd.word{_, _}, _}:
      h
    case Con{Nt.Wd.u32{_}, _}:
      h
    case Con{Nt.Wd.fun{_}, _}:
      h
    case Con{Nt.Wd.exp{_}, _}:
      h
    case Con{Nt.Wd.none{}, _}:
      h
    case Con{Nt.Wd.hdr{_, _}, _}:
      h
    case Con{Nt.Wd.fwd{_}, _}:
      h
    case Con{Nt.Wd.adr{_}, _}:
      h
    case Con{Nt.Wd.num{_}, _}:
      h
    case Con{Nt.Wd.slot{_, _}, _}:
      h
    case Con{Nt.Wd.raw{_}, _}:
      h
    case Con{Nt.Wd.flat{_, _}, _}:
      h
    case Con{Nt.Wd.arr{_, _, _, _}, _}:
      h

# the code finds the flag of the cell, when Emit does not know it
def flag(y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +xs: Pc.Els(), +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +qs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: K.No(Nat.is_eq(U32.to_nat(t), U32.to_nat(j))), +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: Sa.Yes.words(us, i, a, pages), +ft: K.Yes(Nt.Cell.fits(y, Sa.Len(us), us)), +nn: K.No(Nk.is_no(Em.Cell.seen(y, es))), +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}):
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(m0, Sa.Len(us)) && Nat.is_lt(0n, Sa.Len(us)) && Nat.is_lt(Sa.Len(us), 16n), Nt.Wd.all_flagged(us), fits.ctor(us, k, m0, Sa.Len(us), ft)), nn, eu)
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      match es us xs:
        case Nil{} Nil{} Nil{}:
          Pc.none(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, qs, Con{Fg.El.w{16, 0}, st}, h, l)
        case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{_, _}, +xr}:
          (_, fit2) = fit
          (_, sd2) = sd
          %Equal.sym(U32, U32.add(Ar.Off(i), 8), Ar.Off(1n+i), Ar.off.next(i)) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, _, qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Wd.all_data(ur)), 0}, st})
          Nf.flags(er, ur, xr, True{}, 1n+i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit2, sd2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), bd), K.and.r(Nat.is_eq(1n+Sa.Len(ur), 2n), Nt.Wd.all_flagged(ur), {\{Nt.Wd.ptr: _ => _ => _ => _ => h22 => h22; \{Nt.Wd.ctor: _ => h22 => h22; \{Nt.Wd.odd: _ => h22 => h22; \{Nt.Wd.lab: _ => h22 => h22; \{Nt.Wd.rfl: h22 => h22; \{Nt.Wd.opq: h22 => h22; \{Nt.Wd.nil: h22 => h22; \{Nt.Wd.nat: _ => h22 => h22; \{Nt.Wd.word: _ => _ => h22 => h22; \{Nt.Wd.u32: _ => h22 => h22; \{Nt.Wd.fun: _ => h22 => h22; \{Nt.Wd.exp: _ => h22 => h22; \{Nt.Wd.none: h22 => h22; \{Nt.Wd.hdr: _ => _ => h22 => h22; \{Nt.Wd.fwd: _ => h22 => h22; \{Nt.Wd.adr: _ => h22 => h22; \{Nt.Wd.num: _ => h22 => h22; \{Nt.Wd.slot: _ => _ => h22 => h22; \{Nt.Wd.raw: _ => h22 => h22; \{Nt.Wd.flat: _ => _ => h22 => h22; \{Nt.Wd.arr: _ => _ => _ => _ => h22 => h22; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @h22: K.Yes(Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 1n+Sa.Len(ur), Con{w2, ur})) -> K.Yes((Nat.is_eq(1n+Sa.Len(ur), 2n) && Nt.Wd.all_flagged(ur)))}(w, ft)), nn, K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, Nf.both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu)))
        case Nil{} Nil{} Con{_, _}:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, es)), 0}, st}), fit)
        case Nil{} Con{_, _} +xs0:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}), fit)
        case Con{_, _} Nil{} +xs0:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}), fit)
        case Con{_, _} Con{_, _} Nil{}:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}), fit)
        case Con{_, _} Con{_, _} Con{Fg.El.u{_}, _}:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}), fit)
        case Con{_, _} Con{_, _} Con{Fg.El.t{_}, _}:
          K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(Nt.Cell.pair{Bk.Quan.Q0{}}, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, us)), 0}, st}), fit)
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(Sa.Len(us), 2n), Nt.Wd.all_flagged(us), {\{Nil: h2 => h2; \{Con: \{Nt.Wd.ptr: _ => _ => _ => _ => _ => h2 => h2; \{Nt.Wd.ctor: _ => _ => h2 => h2; \{Nt.Wd.odd: _ => _ => h2 => h2; \{Nt.Wd.lab: _ => _ => h2 => h2; \{Nt.Wd.rfl: _ => h2 => h2; \{Nt.Wd.opq: _ => h2 => h2; \{Nt.Wd.nil: _ => h2 => h2; \{Nt.Wd.nat: _ => _ => h2 => h2; \{Nt.Wd.word: _ => _ => _ => h2 => h2; \{Nt.Wd.u32: _ => _ => h2 => h2; \{Nt.Wd.fun: _ => _ => h2 => h2; \{Nt.Wd.exp: _ => _ => h2 => h2; \{Nt.Wd.none: _ => h2 => h2; \{Nt.Wd.hdr: _ => _ => _ => h2 => h2; \{Nt.Wd.fwd: _ => _ => h2 => h2; \{Nt.Wd.adr: _ => _ => h2 => h2; \{Nt.Wd.num: _ => _ => h2 => h2; \{Nt.Wd.slot: _ => _ => _ => h2 => h2; \{Nt.Wd.raw: _ => _ => h2 => h2; \{Nt.Wd.flat: _ => _ => _ => h2 => h2; \{Nt.Wd.arr: _ => _ => _ => _ => _ => h2 => h2; \{}}}}}}}}}}}}}}}}}}}}}}; \{}}} : @us2: Sa.Wds() -> @h2: K.Yes(Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, Sa.Len(us), us2)) -> K.Yes((Nat.is_eq(Sa.Len(us), 2n) && Nt.Wd.all_flagged(us2)))}(us, ft)), nn, eu)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Nf.flags(es, us, xs, True{}, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, K.and.r(Nat.is_eq(Sa.Len(us), 2n), Nt.Wd.all_flagged(us), {\{Nil: h3 => h3; \{Con: \{Nt.Wd.ptr: _ => _ => _ => _ => _ => h3 => h3; \{Nt.Wd.ctor: _ => _ => h3 => h3; \{Nt.Wd.odd: _ => _ => h3 => h3; \{Nt.Wd.lab: _ => _ => h3 => h3; \{Nt.Wd.rfl: _ => h3 => h3; \{Nt.Wd.opq: _ => h3 => h3; \{Nt.Wd.nil: _ => h3 => h3; \{Nt.Wd.nat: _ => _ => h3 => h3; \{Nt.Wd.word: _ => _ => _ => h3 => h3; \{Nt.Wd.u32: _ => _ => h3 => h3; \{Nt.Wd.fun: _ => _ => h3 => h3; \{Nt.Wd.exp: _ => _ => h3 => h3; \{Nt.Wd.none: _ => h3 => h3; \{Nt.Wd.hdr: _ => _ => _ => h3 => h3; \{Nt.Wd.fwd: _ => _ => h3 => h3; \{Nt.Wd.adr: _ => _ => h3 => h3; \{Nt.Wd.num: _ => _ => h3 => h3; \{Nt.Wd.slot: _ => _ => _ => h3 => h3; \{Nt.Wd.raw: _ => _ => h3 => h3; \{Nt.Wd.flat: _ => _ => _ => h3 => h3; \{Nt.Wd.arr: _ => _ => _ => _ => _ => h3 => h3; \{}}}}}}}}}}}}}}}}}}}}}}; \{}}} : @us3: Sa.Wds() -> @h3: K.Yes(Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, Sa.Len(us), us3)) -> K.Yes((Nat.is_eq(Sa.Len(us), 2n) && Nt.Wd.all_flagged(us3)))}(us, ft)), nn, eu)
    case Nt.Cell.con{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}), nn)
    case Nt.Cell.fun{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}), nn)
    case Nt.Cell.exp{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}), nn)
    case Nt.Cell.frame{}:
      K.ft(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.of(y, es, j, Ar.Off(i), qs), Con{Fg.El.w{16, 0}, st}, h, l, qs, Con{Fg.El.w{Nl.Flag(Nt.Cell.is_data(y, us)), 0}, st}), nn)

# the code Em.New.put. k: what Emit knows of the flag
def made(k: Em.Known, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +xs: Pc.Els(), +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: K.No(Nat.is_eq(U32.to_nat(t), U32.to_nat(j))), +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), +f: K.Yes(N.fits(32n, Q.times2(3n, Nat.add(i, a)))), fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: Sa.Yes.words(us, i, a, pages), +ft: K.Yes(Nt.Cell.fits(y, Sa.Len(us), us)), +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +held: Re.Held(n, y), +ek: {Em.Cell.seen(y, es) == k : Em.Known}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.New.put(k, y, es, j, Ar.Off(i), ps), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Te.ptr.is_data(y, us, i, a)), Re.Lw(n, Te.ptr.is_data(y, us, i, a))}, st}):
  match k:
    case Em.Known.no{}:
      %Equal.sym(Bool, Nt.Cell.is_data(y, us), False{}, seen.no(y, es, us, ws, m, gs, pages, eu, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), k, ek) : K.Yes(Nk.is_no(_)); {==} : K.Yes(Nk.is_no(Em.Cell.seen(y, es)))))) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, False{}, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}})}, st})
      Np.pointer(y, False{}, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, j, i, a, ps, st, h, l, rd, at, ap, f)
    case Em.Known.yes{}:
      %Equal.sym(Bool, Nt.Cell.is_data(y, us), True{}, seen.yes(y, es, us, ws, m, gs, pages, eu, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), k, ek) : K.Yes(Nk.is_yes(_)); {==} : K.Yes(Nk.is_yes(Em.Cell.seen(y, es)))))) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Ptr.put(y, True{}, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, _, Nat.add(i, a), True{}})}, st})
      Np.pointer(y, True{}, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, j, i, a, ps, st, h, l, rd, at, ap, f)
    case Em.Known.part{}:
      part(y, Nt.Cell.is_data(y, us), i, Em.Flags.of(y, es, j, Ar.Off(i), Em.Put.or(ps)), a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, ps, st, h, l, rd, at, ap, f, md, held, st2 => h2 => l2 => flag(y, es, us, xs, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Put.or(ps), st2, h2, l2, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit, sd, bd, ft, (%Equal.sym(Em.Known, Em.Cell.seen(y, es), k, ek) : K.No(Nk.is_no(_)); {==} : K.No(Nk.is_no(Em.Cell.seen(y, es)))), eu))
