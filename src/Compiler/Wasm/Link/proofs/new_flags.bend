# Link: the Data flag of a new cell
# =================================
#
# flags: the code Em.Flags.put finds whether the words of a new cell are Data.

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
import ./sim_read.bend as Sr
import ./does.bend as Do
import ./ends.bend as En
import ../../../../Shared/proofs/eight.bend as Ei
import ./new_mem.bend as Nm
import ./new_args.bend as Ar
import ./new_flag.bend as Nl
import ./new_known.bend as Nk
import ./new_seen.bend as Ns
import ../../../../Shared/proofs/split.bend as By

def both(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Sa.Wds()>, +w: Nt.Wd, +vs: Sa.Wds(), e: {Nt.Wds.cons(a, b) == Some{Con{w, vs}} : Maybe<&2, Sa.Wds()>}) -> K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, {b == Some{vs} : Maybe<&2, Sa.Wds()>}):
  match a b:
    case Some{+x} Some{+xs}:
      +q = {K.some.inj(Sa.Wds(), Con{x, xs}, Con{w, vs}, e) : {Con{x, xs} == Con{w, vs} : Sa.Wds()}}
      (Equal.cong(Sa.Wds(), Maybe<&2, Nt.Wd>, l => Some{{\{Con: w2 => _ => w2; \{Nil: x; \{}}} : @ws2: Sa.Wds() -> Nt.Wd}(l)}, Con{x, xs}, Con{w, vs}, q), Equal.cong(Sa.Wds(), Maybe<&2, Sa.Wds()>, l => Some{{\{Con: _ => rest => rest; \{Nil: Nil{}; \{}}} : @ws3: Sa.Wds() -> Sa.Wds()}(l)}, Con{x, xs}, Con{w, vs}, q))
    case Some{+x} None{}:
      K.none.some(Sa.Wds(), K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, {b == Some{vs} : Maybe<&2, Sa.Wds()>}), Con{w, vs}, e)
    case None{} +b0:
      K.none.some(Sa.Wds(), K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, {b0 == Some{vs} : Maybe<&2, Sa.Wds()>}), Con{w, vs}, e)

# the word w is on the stack, after the flag so far. qs: the code after it
def next(+w: Nt.Wd, +hx: U32, +lx: U32, +fw: {Nt.Wd.is_flagged(w) == True{} : Bool}, +b0: Bool, +c: Bool, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +qs: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +md: Nu.Made(n), ri: Re.Is(n, w, hx, lx), ih: @+b: Bool -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, qs, Con{Fg.El.w{Nl.Flag(b), 0}, st}, h2, l2, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b, c)), 0}, st})) ->
  Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), c))), 0}, st}):
  %By.bool(b0, a => {Bool.and(Bool.and(a, Nt.Wd.is_data(w)), c) == Bool.and(a, Bool.and(Nt.Wd.is_data(w), c)) : Bool}, {==}, {==}) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, ps, Con{Fg.El.w{Nl.Flag(_), 0}, st})
  +b1 = Bool.and(b0, Nt.Wd.is_data(w))
  +ex = {Nl.flag.and(b0, w, hx, Nl.word.flag(w, n, hx, lx, md, ri, fw)) : {U32.and(Nl.Flag(b0), hx) == Nl.Flag(b1) : U32}}
  +el = {Equal.trans(U32, U32.and(0, lx), U32.and(lx, 0), 0, Nl.u32.and.comm(0, lx), H.u32.and.zero(lx)) : {U32.and(0, lx) == 0 : U32}}
  Pc.then(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, qs, Con{Fg.El.w{Nl.Flag(b1), 0}, st}, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b1, c)), 0}, st},
    (%ex : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, qs, Con{Fg.El.w{_, 0}, st});
     %el : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, qs, Con{Fg.El.w{U32.and(Nl.Flag(b0), hx), _}, st});
     Pc.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), qs, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, Con{Fg.El.w{U32.and(Nl.Flag(b0), hx), U32.and(0, lx)}, st}, h, l, rd, {==}, {==})
     : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.and(qs), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h, l, qs, Con{Fg.El.w{Nl.Flag(b1), 0}, st})),
    ih(b1))

def stored(+w: Nt.Wd, +hi: U32, +lo: U32, +i: Nat, +a: Nat, +j: U32, +b0: Bool, +c: Bool, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +qs: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +has: A.Has(pages, Nat.add(a, i)), +ew: {Ms.Mem.word(Nat.add(a, i), mem) == H.W64(hi, lo) : Word(64n)}, +md: Nu.Made(n), +ri: Re.Is(n, w, hi, lo),
  +fw: {Nt.Wd.is_flagged(w) == True{} : Bool}, ih: @+b: Bool -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, qs, Con{Fg.El.w{Nl.Flag(b), 0}, st}, h2, l2, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b, c)), 0}, st})) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)})), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), c))), 0}, st}):
  {\{Tuple: +h23 => \{Tuple: +l23 => to => Pc.then.of(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)})), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h23, l23, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), c))), 0}, st}, to, next(w, hi, lo, fw, b0, c, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, qs, ps, st, h23, l23, rd, md, ri, ih)); \{}}; \{}} : @q2: Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)})), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)})), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), c))), 0}, st})}((+p = {Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks} : Pc.Pl}; +fa = N.fits.add(32n, Q.times2(3n, a), Q.times2(3n, i), Ms.has.fits.sum(pages, a, i, few, has)); Pc.then(p, Em.Put.get(j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)})), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, Sr.get.reg(p, j, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Op.Ah(a), Op.Al(a), ap, at), h22 => l22 => Pc.then(p, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h22, l22, Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, Con{Fg.El.u{Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, Pc.frag(p, Em.Put.wrap(Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}), Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h22, l22, Con{Fg.El.u{Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h22, l22, rd, {==}, {==}), h3 => l3 => (%Equal.sym(U32, Op.Al(a), Ar.Off(a), K.p2.snd({Op.Ah(a) == 0 : U32}, {Op.Al(a) == Ar.Off(a) : U32}, Ei.small(a, fa))) : Pc.Runs(p, Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, Con{Fg.El.u{_}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h3, l3, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}); %H.hi.of(hi, lo) : Pc.Runs(p, Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, Con{Fg.El.u{Ar.Off(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h3, l3, Em.Put.and(qs), Con{Fg.El.w{_, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}); %H.lo.of(hi, lo) : Pc.Runs(p, Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, Con{Fg.El.u{Ar.Off(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h3, l3, Em.Put.and(qs), Con{Fg.El.w{H.hi(H.W64(hi, lo)), _}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}); Ps.load32(p, pages, a, i, H.W64(hi, lo), Em.Put.and(qs), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h3, l3, {==}, few, has, ew) : Pc.Runs(p, Con{Em.Instr.load{Ar.Off(i)}, Em.Put.and(qs)}, Con{Fg.El.u{Op.Al(a)}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h3, l3, Em.Put.and(qs), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}))))))

# one word: Emit knows it, or it is in a local, or in the new cell
def one(e: Nt.Exp, +er: List<&2, Nt.Exp>, +ur: Sa.Wds(), +w: Nt.Wd, +hi: U32, +lo: U32, +b0: Bool, +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), +has: A.Has(pages, Nat.add(a, i)), +ri: Re.Is(n, w, hi, lo), +ew: {Ms.Mem.word(Nat.add(a, i), mem) == H.W64(hi, lo) : Word(64n)}, +fw: {Nt.Wd.is_flagged(w) == True{} : Bool},
  +ea: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Nk.is_no(Em.Exp.known(e)) == False{} : Bool}, ih: @+b: Bool -> @+h2: U32 -> @+l2: U32 -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), Con{Fg.El.w{Nl.Flag(b), 0}, st}, h2, l2, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b, Nt.Wd.all_data(ur))), 0}, st})) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(Con{e, er}, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), Nt.Wd.all_data(ur)))), 0}, st}):
  match e:
    case Nt.Exp.imm{+x}:
      %Equal.sym(Bool, Nt.Wd.is_data(w), True{}, (%K.some.inj(Nt.Wd, x, w, ea) : {Nt.Wd.is_data(_) == True{} : Bool}; Nk.not.no.if(Nt.Wd.is_data(x), nn) : {Nt.Wd.is_data(w) == True{} : Bool})) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(_, Nt.Wd.all_data(ur)))), 0}, st})
      ih(b0, h, l)
    case Nt.Exp.loc{+k}:
      {\{Tuple: +hx => \{Tuple: +lx => \{Tuple: ri2 => \{Tuple: +h22 => \{Tuple: +l22 => to => Pc.then.of(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(U32.from_nat(k), Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps))), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps)), Con{Fg.El.w{hx, lx}, Con{Fg.El.w{Nl.Flag(b0), 0}, st}}, h22, l22, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), Nt.Wd.all_data(ur)))), 0}, st}, to, next(w, hx, lx, fw, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h22, l22, rd, md, ri2, ih)); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(U32.from_nat(k), Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps))), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps)), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, w) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(U32.from_nat(k), Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps))), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Bool.and(Nt.Wd.is_data(w), Nt.Wd.all_data(ur)))), 0}, st})}(Sr.loc(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, k, Em.Put.and(Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps)), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, w, hp, ws, m2, gs, pages, s, ea))
    case Nt.Exp.reg{_}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)
    case Nt.Exp.load{_, _}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)
    case Nt.Exp.field{_, _, _}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)
    case Nt.Exp.byte{_, _}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)
    case Nt.Exp.op{_, _, _}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)
    case Nt.Exp.if{_, _, _, _, _}:
      stored(w, hi, lo, i, a, j, b0, Nt.Wd.all_data(ur), fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), ps, st, h, l, rd, at, ap, few, has, ew, md, ri, fw, ih)

# whether all the words us are Data, and b0
def flags(es: List<&2, Nt.Exp>, us: Sa.Wds(), xs: Pc.Els(), +b0: Bool, +i: Nat, +a: Nat, +j: U32, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +rd: Fg.InLocals(t, ls), +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(t), U32.to_nat(j)) == False{} : Bool}, +few: A.Few(pages), +md: Nu.Made(n), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +s: Sa.Sees(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m2, gs, pages), fit: Nm.Fit(n, es, us, xs), sd: Ns.Stored(xs, a, i, Ms.Two.b(mem)), +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +fl: {Nt.Wd.all_flagged(us) == True{} : Bool}, +nn: {Nk.is_no(Em.Exps.known(es)) == False{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}):
  match es us xs:
    case Nil{} Nil{} Nil{}:
      %By.bool(b0, b2 => {b2 == Bool.and(b2, True{}) : Bool}, {==}, {==}) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, ps, Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(_), 0}, st})
      Pc.none(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, ps, Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l)
    case Con{+e, +er} Con{+w, +ur} Con{Fg.El.w{+hi, +lo}, +xr}:
      (ri, fit2) = fit
      (ew, sd2) = sd
      +eb = {both(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), w, ur, eu) : K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>})}
      +nb = {{\{False: \{False: h22 => ({==}, {==}); \{True: h22 => ({==}, h22); \{}}}; \{True: \{False: h22 => (h22, {==}); \{True: h22 => K.ft(K.P2({True{} == False{} : Bool}, {True{} == False{} : Bool}), h22); \{}}}; \{}}} : @b22: Bool -> @c2: Bool -> @h22: {Bool.or(b22, c2) == False{} : Bool} -> K.P2({b22 == False{} : Bool}, {c2 == False{} : Bool})}(Nk.is_no(Em.Exp.known(e)), Nk.is_no(Em.Exps.known(er)), (%Nk.no.and(Em.Exp.known(e), Em.Exps.known(er)) : {_ == False{} : Bool}; nn : {Bool.or(Nk.is_no(Em.Exp.known(e)), Nk.is_no(Em.Exps.known(er))) == False{} : Bool})) : K.P2({Nk.is_no(Em.Exp.known(e)) == False{} : Bool}, {Nk.is_no(Em.Exps.known(er)) == False{} : Bool})}
      +has = {(%K.add.comm(i, a) : A.Has(pages, _); Nm.bound.has(Sa.Len(ur), i, a, pages, bd) : A.Has(pages, Nat.add(a, i))) : A.Has(pages, Nat.add(a, i))}
      one(e, er, ur, w, hi, lo, b0, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, ps, st, h, l, rd, at, ap, few, md, hp, ws, m, m2, gs, s, has, ri, ew, K.and.l(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(ur), fl), K.p2.fst({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, eb), K.p2.fst({Nk.is_no(Em.Exp.known(e)) == False{} : Bool}, {Nk.is_no(Em.Exps.known(er)) == False{} : Bool}, nb),
        b => h2 => l2 => (%Equal.sym(U32, U32.add(Ar.Off(i), 8), Ar.Off(1n+i), Ar.off.next(i)) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, _, ps), Con{Fg.El.w{Nl.Flag(b), 0}, st}, h2, l2, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b, Nt.Wd.all_data(ur))), 0}, st});
          flags(er, ur, xr, b, 1n+i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, ps, st, h2, l2, rd, at, ap, few, md, hp, ws, m, m2, gs, s, fit2, sd2, Nm.bound.next(Sa.Len(ur), i, a, A.Pages.words(pages), bd), K.and.r(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(ur), fl), K.p2.snd({Nk.is_no(Em.Exp.known(e)) == False{} : Bool}, {Nk.is_no(Em.Exps.known(er)) == False{} : Bool}, nb), K.p2.snd({Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Exp.runs(er, ws, m, gs, pages) == Some{ur} : Maybe<&2, Sa.Wds()>}, eb))
          : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(er, j, U32.add(Ar.Off(i), 8), ps), Con{Fg.El.w{Nl.Flag(b), 0}, st}, h2, l2, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b, Nt.Wd.all_data(ur))), 0}, st})))
    case Nil{} Nil{} Con{_, _}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(es))), 0}, st}), fit)
    case Nil{} Con{_, _} +xs0:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}), fit)
    case Con{_, _} Nil{} +xs0:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}), fit)
    case Con{_, _} Con{_, _} Nil{}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}), fit)
    case Con{_, _} Con{_, _} Con{Fg.El.u{_}, _}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}), fit)
    case Con{_, _} Con{_, _} Con{Fg.El.t{_}, _}:
      K.ff(Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Flags.put(es, j, Ar.Off(i), ps), Con{Fg.El.w{Nl.Flag(b0), 0}, st}, h, l, ps, Con{Fg.El.w{Nl.Flag(Bool.and(b0, Nt.Wd.all_data(us))), 0}, st}), fit)
