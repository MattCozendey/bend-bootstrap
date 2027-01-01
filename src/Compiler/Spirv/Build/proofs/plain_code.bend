# SPIR-V Build: word-length, local-count, lack, and Spb.program.plain
# ===================================================================
#
# Proves for any plain-code book ds with Pg.Form.size.defs(ds) <= U32.to_nat(4186111):
#   1. Total linked U32 word length <= 192 * Pg.Form.size.defs(ds) + C_base <= Lk.Code.limit().
#   2. Maximum locals used per function satisfies
#      16 * Bodies.top(bs, 8n) <= 64 * Pg.Form.size.defs(ds) + 5264 <= 16 * Sb.Locals.most().
#   3. No function reference is lacking (Lk.Bodies.lack == False{}).
#   4. Combined with plain_labs.bend, proves Spb.program.plain.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Levels/impl.bend as Lv
import ../../../Code/impl.bend as Cd0
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../Naive/proofs/ghost.bend as Gh
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/plain_each.bend as Pe
import ../../../Flat/proofs/bytes.bend as By
import ../../../Flat/proofs/slim.bend as Sm
import ../../../Flat/proofs/asks.bend as As
import ../../../Flat/proofs/run_levels.bend as L
import ../../../Flat/proofs/weight_place.bend as Pc
import ../../../Flat/proofs/weight_spec.bend as Ws
import ../../../Flat/proofs/weight_kit.bend as Kt
import ../../../Flat/proofs/weight_term.bend as Te
import ../../../Flat/proofs/few_select.bend as Fs2
import ../../../Flat/proofs/few_flat.bend as Ff
import ../../../Flat/proofs/few_code.bend as Fc2
import ../../../Flat/proofs/few_defs.bend as Fd
import ../../../Flat/proofs/few_naive.bend as Fr
import ../../../Flat/proofs/few_terms.bend as Ft
import ../../../Flat/proofs/few_sums.bend as Fm
import ../../../Flat/proofs/whole_plain.bend as Who
import ../../../Drive/impl.bend as Dr
import ../../../Drive/proofs/call_defs.bend as Cf
import ../../../Drive/proofs/prog_land.bend as Land
import ../../../Drive/proofs/prog_part.bend as Part
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as Se
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../../Runtime/proofs/gc_num.bend as Gn
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/whole.bend as Bw
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/prog_ok.bend as Po
import ../impl.bend as Sb
import ../program.bend as Spb
import ./status.bend as St
import ./walk_ends.bend as We
import ./walk_prog.bend as Wp
import ./plain_labs.bend as Plb
import ./rt_len.bend as Rln
import ./rt_top_ok.bend as Rto

# Exact word-length and top-locals measures on SPIR-V Code
# --------------------------------------------------------

def Ref.w(r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{_, _}:
      2n
    case _:
      0n

def Instr.w(i: Cd.Instr) -> Nat:
  match i:
    case Cd.Instr{_, x, y, _, _}:
      4n+Nat.add(Ref.w(x), Ref.w(y))

def Instrs.w(xs: List<&2, Cd.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{i, rest}:
      Nat.add(Instr.w(i), Instrs.w(rest))

def Out.w(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.w(xs)

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def Body.len(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      List.length(&2, Cd.Word32, ws)

def Body.top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}:
      top

def rev.go.len(xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, xs, acc)) == Nat.add(List.length(&2, Cd.Word32, xs), List.length(&2, Cd.Word32, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, rest, Con{x, acc})),
        Nat.add(List.length(&2, Cd.Word32, rest), 1n+List.length(&2, Cd.Word32, acc)),
        1n+Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, Cd.Word32, acc)),
        rev.go.len(rest, Con{x, acc}), K.add.succ(List.length(&2, Cd.Word32, rest), List.length(&2, Cd.Word32, acc)))

def mode.words.len(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tl)) == Nat.add(Ref.w(r), List.length(&2, Cd.Word32, tl)) : Nat}:
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def modes.instr.len(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, r)) == 4n+List.length(&2, Cd.Word32, r) : Nat}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def instrs.words.len(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, Cd.Instrs.words(xs, at, ks)) == Nat.add(Instrs.w(xs), List.length(&2, Cd.Word32, ks)) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{})),
        Nat.add(List.length(&2, Cd.Word32, ks), 0n), List.length(&2, Cd.Word32, ks),
        rev.go.len(ks, Nil{}), K.add.zero(List.length(&2, Cd.Word32, ks)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
      +emw : {List.length(&2, Cd.Word32, mw) == Nat.add(Ref.w(x), Ref.w(y)) : Nat} =
        Equal.trans(Nat, List.length(&2, Cd.Word32, mw),
          Nat.add(Ref.w(x), List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{}))),
          Nat.add(Ref.w(x), Ref.w(y)),
          mode.words.len(x, at, Cd.Mode.words(my, Nil{})),
          Equal.cong(Nat, Nat, k => Nat.add(Ref.w(x), k),
            List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{})), Ref.w(y),
            Equal.trans(Nat, List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{})), Nat.add(Ref.w(y), 0n), Ref.w(y),
              mode.words.len(y, a2, Nil{}), K.add.zero(Ref.w(y)))))
      +eks2 : {List.length(&2, Cd.Word32, ks2) == Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)) : Nat} =
        Equal.trans(Nat, List.length(&2, Cd.Word32, ks2),
          Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks)),
          Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)),
          rev.go.len(mw, ks),
          Equal.cong(Nat, Nat, k => Nat.add(k, List.length(&2, Cd.Word32, ks)), List.length(&2, Cd.Word32, mw), Nat.add(Ref.w(x), Ref.w(y)), emw))
      +ih = instrs.words.len(rest, at2, ks2)
      +estep = modes.instr.len(mx, my, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2))
      +e1 : {List.length(&2, Cd.Word32, Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks)) == Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))) : Nat} =
        Equal.trans(Nat, List.length(&2, Cd.Word32, Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks)),
          4n+List.length(&2, Cd.Word32, Cd.Instrs.words(rest, at2, ks2)),
          Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
          estep,
          Equal.cong(Nat, Nat, k => 4n+k,
            List.length(&2, Cd.Word32, Cd.Instrs.words(rest, at2, ks2)),
            Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
            Equal.trans(Nat, List.length(&2, Cd.Word32, Cd.Instrs.words(rest, at2, ks2)),
              Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks2)),
              Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
              ih,
              Equal.trans(Nat, Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks2)),
                Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))),
                Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
                Equal.cong(Nat, Nat, k => Nat.add(Instrs.w(rest), k), List.length(&2, Cd.Word32, ks2), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks)), eks2),
                Equal.trans(Nat, Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))),
                  Nat.add(Nat.add(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y))), List.length(&2, Cd.Word32, ks)),
                  Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
                  Equal.sym(Nat, Nat.add(Nat.add(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y))), List.length(&2, Cd.Word32, ks)),
                    Nat.add(Instrs.w(rest), Nat.add(Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))),
                    K.add.assoc(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y)), List.length(&2, Cd.Word32, ks))),
                  Equal.trans(Nat, Nat.add(Nat.add(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y))), List.length(&2, Cd.Word32, ks)),
                    Nat.add(Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest)), List.length(&2, Cd.Word32, ks)),
                    Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
                    Equal.cong(Nat, Nat, k => Nat.add(k, List.length(&2, Cd.Word32, ks)),
                      Nat.add(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y))),
                      Nat.add(Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest)),
                      K.add.comm(Instrs.w(rest), Nat.add(Ref.w(x), Ref.w(y)))),
                    K.add.assoc(Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest), List.length(&2, Cd.Word32, ks))))))))
      Equal.trans(Nat, List.length(&2, Cd.Word32, Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks)),
        Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
        Nat.add(Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest)), List.length(&2, Cd.Word32, ks)),
        e1,
        Equal.sym(Nat, Nat.add(Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest)), List.length(&2, Cd.Word32, ks)),
          Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Nat.add(Instrs.w(rest), List.length(&2, Cd.Word32, ks))),
          K.add.assoc(4n+Nat.add(Ref.w(x), Ref.w(y)), Instrs.w(rest), List.length(&2, Cd.Word32, ks))))

def out.body.len(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.len(Cd.Out.body(o, f, k)) == 1n+Out.w(o) : Nat}:
  match o:
    case Cd.Out{+n, _, +xs}:
      Equal.cong(Nat, Nat, m => 1n+m,
        List.length(&2, Cd.Word32, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})), Instrs.w(xs),
        Equal.trans(Nat, List.length(&2, Cd.Word32, Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})),
          Nat.add(Instrs.w(xs), 0n), Instrs.w(xs),
          instrs.words.len(xs, U32.shln(n, 2n), Nil{}), K.add.zero(Instrs.w(xs))))

def out.body.top(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.top(Cd.Out.body(o, f, k)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

# Small arithmetic and max helpers
# --------------------------------

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def le.eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Le(a, b):
  %Equal.sym(Nat, a, b, e) : Le(_, b)
  K.le.refl(b)

def max.mono(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: Le(a1, a2), hb: Le(b1, b2)) -> Le(Nat.max(a1, b1), Nat.max(a2, b2)):
  As.max.le(a1, b1, Nat.max(a2, b2),
    K.le.trans(a1, a2, Nat.max(a2, b2), ha, As.max.l(a2, b2)),
    K.le.trans(b1, b2, Nat.max(a2, b2), hb, As.max.r(a2, b2)))

# Out combinator bounds (words + top, parametric over any tail r)
# ---------------------------------------------------------------

def ref.w.le(r: Cd.Ref) -> Le(Ref.w(r), 2n):
  match r:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def out.ins.w(o: Cd.Out, +i: Cd.Instr) -> {Out.w(Cd.Out.ins(o, i)) == Nat.add(Instr.w(i), Out.w(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.ins.top(o: Cd.Out, +i: Cd.Instr) -> {Out.top(Cd.Out.ins(o, i)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.w(o: Cd.Out, +i: Nat) -> {Out.w(Cd.Out.uses(o, i)) == Out.w(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.top(o: Cd.Out, +i: Nat) -> {Out.top(Cd.Out.uses(o, i)) == Nat.max(1n+i, Out.top(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def put.w(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  {Out.w(Cd.Put(o, x, y, d, r)) == Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)) : Nat}:
  out.ins.w(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def put.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Put(o, x, y, d, r)), 8n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Put(o, x, y, d, r)), Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)), put.w(o, x, y, d, r)) : Le(_, 8n+Out.w(r))
  Li.le([Ref.w(x), Ref.w(y), Out.w(r)], [Li.F{Li.V{0n}, Li.C{2n}}, Li.F{Li.V{1n}, Li.C{2n}}], Li.P{Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.V{2n}}, Li.P{Li.C{8n}, Li.V{2n}}, (ref.w.le(x), (ref.w.le(y), {==})))

def put.w.one(+o: Ma.Op, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), 6n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), Nat.add(4n+Nat.add(Ref.w(x), 0n), Out.w(r)), put.w(o, x, Cd.Ref.any{}, d, r)) : Le(_, 6n+Out.w(r))
  Li.le([Ref.w(x), Out.w(r)], [Li.F{Li.V{0n}, Li.C{2n}}], Li.P{Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.C{0n}}}, Li.V{1n}}, Li.P{Li.C{6n}, Li.V{1n}}, (ref.w.le(x), {==}))

def put.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Put(o, x, y, d, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def give.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Give(o, x, y, d, r)), 8n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, y, d, r)), Out.w(Cd.Put(o, x, y, d, r)), out.uses.w(Cd.Put(o, x, y, d, r), d)) : Le(_, 8n+Out.w(r))
  put.w.le(o, x, y, d, r)

def give.w.one(+o: Ma.Op, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), 6n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), out.uses.w(Cd.Put(o, x, Cd.Ref.any{}, d, r), d)) : Le(_, 6n+Out.w(r))
  put.w.one(o, x, d, r)

def give.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Give(o, x, y, d, r)) == Nat.max(1n+d, Out.top(r)) : Nat}:
  Equal.trans(Nat, Out.top(Cd.Give(o, x, y, d, r)), Nat.max(1n+d, Out.top(Cd.Put(o, x, y, d, r))), Nat.max(1n+d, Out.top(r)),
    out.uses.top(Cd.Put(o, x, y, d, r), d),
    Equal.cong(Nat, Nat, m => Nat.max(1n+d, m), Out.top(Cd.Put(o, x, y, d, r)), Out.top(r), put.top(o, x, y, d, r)))

def test.w(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) ->
  {Out.w(Cd.Test(o, x, y, k, r)) == Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)) : Nat}:
  out.ins.w(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def test.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> Le(Out.w(Cd.Test(o, x, y, k, r)), 8n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Test(o, x, y, k, r)), Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)), test.w(o, x, y, k, r)) : Le(_, 8n+Out.w(r))
  Li.le([Ref.w(x), Ref.w(y), Out.w(r)], [Li.F{Li.V{0n}, Li.C{2n}}, Li.F{Li.V{1n}, Li.C{2n}}], Li.P{Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.V{2n}}, Li.P{Li.C{8n}, Li.V{2n}}, (ref.w.le(x), (ref.w.le(y), {==})))

def test.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> {Out.top(Cd.Test(o, x, y, k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def go.w(+k: U32, +r: Cd.Out) -> {Out.w(Cd.Go(k, r)) == 4n+Out.w(r) : Nat}:
  out.ins.w(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def go.top(+k: U32, +r: Cd.Out) -> {Out.top(Cd.Go(k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def last.w(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) ->
  {Out.w(Cd.Last(o, x, y, i, d, r)) == Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)) : Nat}:
  out.ins.w(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def last.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> Le(Out.w(Cd.Last(o, x, y, i, d, r)), 8n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Last(o, x, y, i, d, r)), Nat.add(4n+Nat.add(Ref.w(x), Ref.w(y)), Out.w(r)), last.w(o, x, y, i, d, r)) : Le(_, 8n+Out.w(r))
  Li.le([Ref.w(x), Ref.w(y), Out.w(r)], [Li.F{Li.V{0n}, Li.C{2n}}, Li.F{Li.V{1n}, Li.C{2n}}], Li.P{Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.V{2n}}, Li.P{Li.C{8n}, Li.V{2n}}, (ref.w.le(x), (ref.w.le(y), {==})))

def last.w.one(+o: Ma.Op, +x: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> Le(Out.w(Cd.Last(o, x, Cd.Ref.any{}, i, d, r)), 6n+Out.w(r)):
  %Equal.sym(Nat, Out.w(Cd.Last(o, x, Cd.Ref.any{}, i, d, r)), Nat.add(4n+Nat.add(Ref.w(x), 0n), Out.w(r)), last.w(o, x, Cd.Ref.any{}, i, d, r)) : Le(_, 6n+Out.w(r))
  Li.le([Ref.w(x), Out.w(r)], [Li.F{Li.V{0n}, Li.C{2n}}], Li.P{Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.C{0n}}}, Li.V{1n}}, Li.P{Li.C{6n}, Li.V{1n}}, (ref.w.le(x), {==}))

def last.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> {Out.top(Cd.Last(o, x, y, i, d, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def steps.w.le(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> Le(Out.w(Cd.Steps.put(ss, h, k, r)), Nat.add(Nat.mul(8n, List.length(&2, Cd.Step, ss)), Out.w(r))):
  match ss:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +o1 = Cd.Steps.put(rest, h, k, r)
      Li.le([Out.w(Cd.Test(o, x, y, k, o1)), Out.w(o1), List.length(&2, Cd.Step, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{8n, Li.V{2n}}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{8n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}, (test.w.le(o, x, y, k, o1), (steps.w.le(rest, h, k, r), {==})))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +o1 = Cd.Steps.put(rest, h, k, r)
      Li.le([Out.w(Cd.Test(Ma.Op.no{o}, x, y, h, o1)), Out.w(o1), List.length(&2, Cd.Step, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{8n, Li.V{2n}}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{8n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}, (test.w.le(Ma.Op.no{o}, x, y, h, o1), (steps.w.le(rest, h, k, r), {==})))

def steps.top(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> {Out.top(Cd.Steps.put(ss, h, k, r)) == Out.top(r) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      Equal.trans(Nat, Out.top(Cd.Test(o, x, y, k, Cd.Steps.put(rest, h, k, r))), Out.top(Cd.Steps.put(rest, h, k, r)), Out.top(r),
        test.top(o, x, y, k, Cd.Steps.put(rest, h, k, r)), steps.top(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      Equal.trans(Nat, Out.top(Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))), Out.top(Cd.Steps.put(rest, h, k, r)), Out.top(r),
        test.top(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r)), steps.top(rest, h, k, r))

def steps.join.len(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>) ->
  {List.length(&2, Cd.Step, Cd.Steps.join(xs, ys)) == Nat.add(List.length(&2, Cd.Step, xs), List.length(&2, Cd.Step, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Cd.Step, Cd.Steps.join(rest, ys)), Nat.add(List.length(&2, Cd.Step, rest), List.length(&2, Cd.Step, ys)), steps.join.len(rest, ys))

def special.is.len(s: Nt.Special, +x: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Special.is(s, x)), 1n):
  match s:
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      {==}

def pick.step.len(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +k: Nat,
  hx: Le(List.length(&2, Cd.Step, xs), k), hy: Le(List.length(&2, Cd.Step, ys), k)) ->
  Le(List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, xs, ys)), k):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def count.is.len(n: Nat, +x: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      pick.step.len(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(x), 1n, {==}, {==})

def cell.is.len(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Cell.is(n, k, x)), 1n):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      pick.step.len(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(x), 1n, {==}, {==})

def fields.is.len(s: Nt.Special, +n: Nat, +x: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Fields.is(s, n, x)), 2n):
  match s:
    case Nt.Special.none{}:
      K.le.succ(List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len(n, x))
    case Nt.Special.zero{}:
      count.is.len(n, x)
    case Nt.Special.succ{}:
      count.is.len(n, x)
    case Nt.Special.wnil{}:
      count.is.len(n, x)
    case Nt.Special.wcon{}:
      count.is.len(n, x)
    case Nt.Special.u32{}:
      count.is.len(n, x)

def test.steps.len(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), 2n):
  match o:
    case Nt.Test.eq{}:
      {==}
    case Nt.Test.lt{}:
      {==}
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{+k}:
      +s = Nt.Special.of(k)
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Steps.join(Cd.Special.is(s, x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}])),
        Nat.add(List.length(&2, Cd.Step, Cd.Special.is(s, x)), 1n), steps.join.len(Cd.Special.is(s, x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}])) : Le(_, 2n)
      Li.le([List.length(&2, Cd.Step, Cd.Special.is(s, x))], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.C{1n}}, Li.C{2n}, (special.is.len(s, x), {==}))
    case Nt.Test.count{+k, +n}:
      fields.is.len(Nt.Special.of(k), n, x)
    case Nt.Test.exact{+k, +n}:
      +s = Nt.Special.of(k)
      +p = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{})
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Steps.join(p, Cd.Cell.is(n, k, x))),
        Nat.add(List.length(&2, Cd.Step, p), List.length(&2, Cd.Step, Cd.Cell.is(n, k, x))), steps.join.len(p, Cd.Cell.is(n, k, x))) : Le(_, 2n)
      Li.le([List.length(&2, Cd.Step, p), List.length(&2, Cd.Step, Cd.Cell.is(n, k, x))], [Li.F{Li.V{0n}, Li.C{1n}}, Li.F{Li.V{1n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}, (pick.step.len(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}, 1n, special.is.len(s, x), {==}), (cell.is.len(n, k, x), {==})))
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      {==}
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{r}:
      match r:
        case Nt.Rel.eq{}:
          {==}
        case Nt.Rel.lt{}:
          {==}
        case Nt.Rel.bit{}:
          {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

def test.steps.w.le(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out) ->
  Le(Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), 16n+Out.w(r)):
  Li.le([Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.M{8n, Li.V{1n}}, Li.V{2n}}}, Li.W{8n, Li.V{1n}, Li.C{2n}}], Li.V{0n}, Li.P{Li.C{16n}, Li.V{2n}}, (steps.w.le(Cd.Test.steps(o, x, y), h, k, r), (test.steps.len(o, x, y), {==})))

def calc.w.le(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Calc.put(c, d, r)), 16n+Out.w(r)):
  match c:
    case Cd.Calc{+o, +x, +y}:
      Li.le([Out.w(Cd.Give(o, x, y, d, r)), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}}], Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}, (give.w.le(o, x, y, d, r), {==}))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      Li.le([Out.w(Cd.Give(o, x, y, d, o1)), Out.w(o1), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{16n}, Li.V{2n}}, (give.w.le(o, x, y, d, o1), (give.w.le(p, Cd.Ref.local{d}, z, d, r), {==})))

def calc.top(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Calc.put(c, d, r)), Nat.max(1n+d, Out.top(r))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      le.eq(Out.top(Cd.Give(o, x, y, d, r)), Nat.max(1n+d, Out.top(r)), give.top(o, x, y, d, r))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      %Equal.sym(Nat, Out.top(Cd.Give(o, x, y, d, o1)), Nat.max(1n+d, Out.top(o1)), give.top(o, x, y, d, o1)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(o1), Nat.max(1n+d, Out.top(r)), give.top(p, Cd.Ref.local{d}, z, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))

def field.w.non(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))), 36n+Out.w(r)):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +ca = Cd.Calc.put(Cd.Special.field(s, i, x), d, g)
  +ts = Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)
  Li.le([Out.w(ts), Out.w(ca), Out.w(g), Out.w(cell), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{4n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{8n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{36n}, Li.V{4n}}, (test.w.le(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca),
     (calc.w.le(Cd.Special.field(s, i, x), d, g),
      (le.eq(Out.w(g), 4n+Out.w(cell), go.w(Cd.Out.count(r), cell)),
       (give.w.le(Ma.Op.load{}, x, Cd.Num(i), d, r), {==})))))

def field.w.le(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Field.put(s, i, x, d, r)), 36n+Out.w(r)):
  match s:
    case Nt.Special.none{}:
      Li.le([Out.w(Cd.Load.put(x, i, d, r)), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}}], Li.V{0n}, Li.P{Li.C{36n}, Li.V{1n}}, (give.w.le(Ma.Op.load{}, x, Cd.Num(i), d, r), {==}))
    case Nt.Special.zero{}:
      field.w.non(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      field.w.non(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      field.w.non(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      field.w.non(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      field.w.non(Nt.Special.u32{}, i, x, d, r)

def field.top.non(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))), Nat.max(1n+d, Out.top(r))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +ca = Cd.Calc.put(Cd.Special.field(s, i, x), d, g)
  %Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)), Out.top(ca), test.top(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)) : Le(_, Nat.max(1n+d, Out.top(r)))
  K.le.trans(Out.top(ca), Nat.max(1n+d, Out.top(g)), Nat.max(1n+d, Out.top(r)),
    calc.top(Cd.Special.field(s, i, x), d, g),
    (%Equal.sym(Nat, Out.top(g), Out.top(cell), go.top(Cd.Out.count(r), cell)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(cell), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.load{}, x, Cd.Num(i), d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))))

def field.top(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Field.put(s, i, x, d, r)), Nat.max(1n+d, Out.top(r))):
  match s:
    case Nt.Special.none{}:
      le.eq(Out.top(Cd.Load.put(x, i, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.load{}, x, Cd.Num(i), d, r))
    case Nt.Special.zero{}:
      field.top.non(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      field.top.non(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      field.top.non(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      field.top.non(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      field.top.non(Nt.Special.u32{}, i, x, d, r)

# Simple Native expressions (every env entry in plain Select)
# -----------------------------------------------------------

def Simple(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.loc{_}:
      True{}
    case Nt.Exp.imm{_}:
      True{}
    case Nt.Exp.load{Nt.Exp.loc{_}, i}:
      Nat.is_lt(i, 1000n)
    case _:
      False{}

def ExpsSimple(es: List<&2, Nt.Exp>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Simple(e) && ExpsSimple(rest)

def exps.simple.app(xs: List<&2, Nt.Exp>, +ys: List<&2, Nt.Exp>,
  +hx: {ExpsSimple(xs) == True{} : Bool}, hy: {ExpsSimple(ys) == True{} : Bool}) ->
  {ExpsSimple(List.append(&2, Nt.Exp, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+e, +rest}:
      K.and.i(Simple(e), ExpsSimple(List.append(&2, Nt.Exp, rest, ys)),
        K.and.l(Simple(e), ExpsSimple(rest), hx),
        exps.simple.app(rest, ys, K.and.r(Simple(e), ExpsSimple(rest), hx), hy))

def env.at.simple(es: List<&2, Nt.Exp>, +i: Nat, h: {ExpsSimple(es) == True{} : Bool}) ->
  {Simple(Sl.Exp.or(List.get(&2, Nt.Exp, es, i))) == True{} : Bool}:
  match es i:
    case Nil{} _:
      {==}
    case Con{+e, +rest} 0n:
      K.and.l(Simple(e), ExpsSimple(rest), h)
    case Con{+e, +rest} 1n+(+j):
      env.at.simple(rest, j, K.and.r(Simple(e), ExpsSimple(rest), h))

def Env.es(senv: Sl.Env) -> List<&2, Nt.Exp>:
  match senv:
    case Sl.Env{_, es}:
      es

def atom.simple(senv: Sl.Env, a: Fl.Atom, h: {ExpsSimple(Env.es(senv)) == True{} : Bool}) ->
  {Simple(Sl.Atom.exp(senv, a)) == True{} : Bool}:
  match senv a:
    case Sl.Env{+n, +es} Fl.Atom.loc{+i}:
      env.at.simple(es, Nat.sub(n, 1n+i), h)
    case Sl.Env{_, _} Fl.Atom.imm{_}:
      {==}

def atoms.simple(+senv: Sl.Env, as: List<&2, Fl.Atom>, +h: {ExpsSimple(Env.es(senv)) == True{} : Bool}) ->
  {ExpsSimple(Sl.Atom.exps(senv, as)) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.and.i(Simple(Sl.Atom.exp(senv, a)), ExpsSimple(Sl.Atom.exps(senv, rest)), atom.simple(senv, a, h), atoms.simple(senv, rest, h))

def env.with.simple(xs: List<&2, Nt.Exp>, senv: Sl.Env,
  +hx: {ExpsSimple(xs) == True{} : Bool}, hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}) ->
  {ExpsSimple(Env.es(Sl.Env.with(xs, senv))) == True{} : Bool}:
  match xs senv:
    case Nil{} Sl.Env{_, _}:
      hs
    case Con{+e, +rest} Sl.Env{+n, +es}:
      env.with.simple(rest, Sl.Env{1n+n, Con{e, es}},
        K.and.r(Simple(e), ExpsSimple(rest), hx),
        K.and.i(Simple(e), ExpsSimple(es), K.and.l(Simple(e), ExpsSimple(rest), hx), hs))

def exp.locs.simple(n: Nat, +i: Nat, +es: List<&2, Nt.Exp>, h: {ExpsSimple(es) == True{} : Bool}) ->
  {ExpsSimple(Sl.Exp.locs(n, i, es)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      exp.locs.simple(p, 1n+i, es, h)

def exp.loads.simple(n: Nat, +l: Nat, +i: Nat, +h: Le(Nat.add(n, i), 1000n)) ->
  {ExpsSimple(Sl.Exp.loads(n, l, i)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hlt : {Nat.is_lt(i, 1000n) == True{} : Bool} =
        K.le.lt(i, 1000n, Li.le([p, i], [Li.F{Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.C{1000n}}], Li.P{Li.C{1n}, Li.V{1n}}, Li.C{1000n}, (h, {==})))
      +hnext : Le(Nat.add(p, 1n+i), 1000n) =
        (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Le(_, 1000n); h)
      K.and.i(Nat.is_lt(i, 1000n), ExpsSimple(Sl.Exp.loads(p, l, 1n+i)), hlt, exp.loads.simple(p, l, 1n+i, hnext))

# Simple Exp.put / Exp.need / Exp.next bounds
# -------------------------------------------

def simple.put.w(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Out.w(Cd.Exp.put(e, d, t, r)), 6n+Out.w(r)):
  match e h:
    case Nt.Exp.loc{+i} _:
      give.w.one(Ma.Op.move{}, Cd.Ref.local{i}, d, r)
    case Nt.Exp.imm{+w} _:
      give.w.one(Ma.Op.move{}, Cd.Wd.ref(w), d, r)
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, hlt) :
        Le(Out.w(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)),
          Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i), Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
          Bool.pick(Cd.Out, True{}, Cd.Load.put(Cd.Ref.local{j}, i, d, r), Cd.Exp.put(Nt.Exp.loc{j}, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), 6n+Out.w(r))
      give.w.one(Ma.Op.move{}, Cd.Ref.cell{j, i}, d, r)
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.imm{w}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{j}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{x, k}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.field{k, x, j}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k, x, j}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.field{k, x, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.op{o, x, y}, d, t, r)), 6n+Out.w(r)), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.if{o, x, y, a, b}, d, t, r)), 6n+Out.w(r)), hf)

def simple.put.top(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Out.top(Cd.Exp.put(e, d, t, r)), Nat.max(1n+d, Out.top(r))):
  match e h:
    case Nt.Exp.loc{+i} _:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r))
    case Nt.Exp.imm{+w} _:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r))
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, hlt) :
        Le(Out.top(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)),
          Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i), Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
          Bool.pick(Cd.Out, True{}, Cd.Load.put(Cd.Ref.local{j}, i, d, r), Cd.Exp.put(Nt.Exp.loc{j}, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), Nat.max(1n+d, Out.top(r)))
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.cell{j, i}, Cd.Ref.any{}, d, r))
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.imm{w}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{j}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{x, k}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.field{k, x, j}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k, x, j}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.field{k, x, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.op{o, x, y}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.if{o, x, y, a, b}, d, t, r)), Nat.max(1n+d, Out.top(r))), hf)

def simple.place.true(e: Nt.Exp, h: {Simple(e) == True{} : Bool}) ->
  {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})) == True{} : Bool}:
  match e h:
    case Nt.Exp.loc{_} _:
      {==}
    case Nt.Exp.imm{_} _:
      {==}
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, hlt) : {Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)) == True{} : Bool}
      {==}
    case Nt.Exp.reg{i} hf:
      K.ff({True{} == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.imm{w}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.reg{j}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.load{x, k}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.load{x, k}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.field{k, x, j}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.field{k, x, j}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.byte{x, y}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.field{k, x, i} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.field{k, x, i}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.byte{x, y}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.op{o, x, y}, True{})) == True{} : Bool}, hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff({Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.if{o, x, y, a, b}, True{})) == True{} : Bool}, hf)

def simple.need.true(+e: Nt.Exp, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  {Cd.Exp.need(e, True{}, t, r) == r : Cd.Out}:
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, h)) :
    {Bool.pick(Cd.Out, _, r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}
  {==}

def simple.next.true(+e: Nt.Exp, +t: Nat, h: {Simple(e) == True{} : Bool}) -> {Cd.Exp.next(e, True{}, t) == t : Nat}:
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, h)) :
    {Bool.pick(Nat, _, t, 1n+t) == t : Nat}
  {==}

def pick.out.w(b: Bool, +a: Cd.Out, +c: Cd.Out, +k: Nat, ha: Le(Out.w(a), k), hc: Le(Out.w(c), k)) ->
  Le(Out.w(Bool.pick(Cd.Out, b, a, c)), k):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.out.top(b: Bool, +a: Cd.Out, +c: Cd.Out, +k: Nat, ha: Le(Out.top(a), k), hc: Le(Out.top(c), k)) ->
  Le(Out.top(Bool.pick(Cd.Out, b, a, c)), k):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def pick.nat.succ(b: Bool, +t: Nat) -> Le(Bool.pick(Nat, b, t, 1n+t), 1n+t):
  match b:
    case True{}:
      K.le.succ(t, t, K.le.refl(t))
    case False{}:
      K.le.refl(1n+t)

def exp.next.le(e: Nt.Exp, ok: Bool, +t: Nat) -> Le(Cd.Exp.next(e, ok, t), 1n+t):
  pick.nat.succ(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), t)

def simple.need.w(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Out.w(Cd.Exp.need(e, ok, t, r)), 6n+Out.w(r)):
  pick.out.w(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), 6n+Out.w(r),
    Li.le([Out.w(r)], Nil{}, Li.V{0n}, Li.P{Li.C{6n}, Li.V{0n}}, {==}),
    simple.put.w(e, t, t, r, h))

def simple.need.top(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Out.top(Cd.Exp.need(e, ok, t, r)), Nat.max(1n+t, Out.top(r))):
  pick.out.top(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), Nat.max(1n+t, Out.top(r)),
    As.max.r(1n+t, Out.top(r)), simple.put.top(e, t, t, r, h))

# Args, Jump, Call, Goto, Cell bounds for Simple expressions
# ----------------------------------------------------------

def args.one.w(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hx: {Simple(x) == True{} : Bool}) ->
  Le(Out.w(Cd.Args.one(one, x, i, t, r)), 6n+Out.w(r)):
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)),
    Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    simple.need.true(x, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx)) : Le(Out.w(_), 6n+Out.w(r))
  put.w.one(one, Cd.Exp.ref(x, True{}, t), i, r)

def args.one.top(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hx: {Simple(x) == True{} : Bool}) ->
  {Out.top(Cd.Args.one(one, x, i, t, r)) == Out.top(r) : Nat}:
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)),
    Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    simple.need.true(x, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx)) : {Out.top(_) == Out.top(r) : Nat}
  put.top(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)

def args.two.w(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.w(Cd.Args.two(two, x, y, i, t, r)), 14n+Out.w(r)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, q), q, simple.need.true(x, t, q, hx)) : Le(Out.w(_), 14n+Out.w(r))
  Li.le([Out.w(q), Out.w(p), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{14n}, Li.V{2n}}, (simple.need.w(y, ok, u, p, hy), (put.w.le(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r), {==})))

def args.two.top(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.top(Cd.Args.two(two, x, y, i, t, r)), Nat.max(1n+t, Out.top(r))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, q), q, simple.need.true(x, t, q, hx)) : Le(Out.top(_), Nat.max(1n+t, Out.top(r)))
  K.le.trans(Out.top(q), Nat.max(1n+u, Out.top(p)), Nat.max(1n+t, Out.top(r)),
    simple.need.top(y, ok, u, p, hy),
    (%Equal.sym(Nat, u, t, simple.next.true(x, t, hx)) : Le(Nat.max(1n+_, Out.top(p)), Nat.max(1n+t, Out.top(r)));
     %Equal.sym(Nat, Out.top(p), Out.top(r), put.top(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Out.top(r)));
     K.le.refl(Nat.max(1n+t, Out.top(r)))))

def jump.put.w(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.w(Cd.Jump.put(es, f, i, t, r)), Nat.add(4n, Nat.add(Nat.mul(8n, List.length(&2, Nt.Exp, es)), Out.w(r)))):
  match es:
    case Nil{}:
      le.eq(Out.w(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), 4n+Out.w(r), last.w(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r))
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      Li.le([Out.w(Cd.Exp.need(x, False{}, t, l)), Out.w(l), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{12n}, Li.V{2n}}, (simple.need.w(x, False{}, t, l, hx), (last.w.one(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), i, f, r), {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      Li.le([Out.w(Cd.Exp.need(x, False{}, t, q)), Out.w(q), Out.w(l), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{8n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.V{3n}}, (simple.need.w(x, False{}, t, q, hx), (simple.need.w(y, False{}, u, l, hy), (last.w.le(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r), {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      Li.le([Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Out.w(j), List.length(&2, Nt.Exp, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{14n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{4n}, Li.P{Li.M{8n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}}}], Li.V{0n}, Li.P{Li.C{4n}, Li.P{Li.M{8n, Li.P{Li.C{3n}, Li.V{2n}}}, Li.V{3n}}}, (args.two.w(Ma.Op.arg_two{}, x, y, i, t, j, hx, hy), (jump.put.w(Con{z, rest}, f, 2n+i, t, r, hr), {==})))

def jump.put.top(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.top(Cd.Jump.put(es, f, i, t, r)), Nat.max(2n+t, Out.top(r))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Out.top(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), Out.top(r), last.top(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)) : Le(_, Nat.max(2n+t, Out.top(r)))
      As.max.r(2n+t, Out.top(r))
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      K.le.trans(Out.top(Cd.Exp.need(x, False{}, t, l)), Nat.max(1n+t, Out.top(l)), Nat.max(2n+t, Out.top(r)),
        simple.need.top(x, False{}, t, l, hx),
        (%Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)) : Le(Nat.max(1n+t, _), Nat.max(2n+t, Out.top(r)));
         max.mono(1n+t, 2n+t, Out.top(r), Out.top(r), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), K.le.refl(Out.top(r)))))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Out.top(q), Nat.max(2n+t, Out.top(r))) =
        K.le.trans(Out.top(q), Nat.max(1n+u, Out.top(l)), Nat.max(2n+t, Out.top(r)),
          simple.need.top(y, False{}, u, l, hy),
          (%Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)) : Le(Nat.max(1n+u, _), Nat.max(2n+t, Out.top(r)));
           max.mono(1n+u, 2n+t, Out.top(r), Out.top(r), exp.next.le(x, False{}, t), K.le.refl(Out.top(r)))))
      K.le.trans(Out.top(Cd.Exp.need(x, False{}, t, q)), Nat.max(1n+t, Out.top(q)), Nat.max(2n+t, Out.top(r)),
        simple.need.top(x, False{}, t, q, hx),
        As.max.le(1n+t, Out.top(q), Nat.max(2n+t, Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Out.top(r))), hq))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      K.le.trans(Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Nat.max(1n+t, Out.top(j)), Nat.max(2n+t, Out.top(r)),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, j, hx, hy),
        As.max.le(1n+t, Out.top(j), Nat.max(2n+t, Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Out.top(r))),
          jump.put.top(Con{z, rest}, f, 2n+i, t, r, hr)))

def call.put.w(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.w(Cd.Call.put(es, f, d, i, t, r)), Nat.add(8n, Nat.add(Nat.mul(7n, List.length(&2, Nt.Exp, es)), Out.w(r)))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Out.w(Cd.Out.uses(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d)),
        Out.w(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)),
        out.uses.w(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d)) : Le(_, 8n+Out.w(r))
      last.w.le(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u = Cd.Out.uses(l, d)
      Li.le([Out.w(Cd.Exp.need(x, False{}, t, u)), Out.w(u), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{15n}, Li.V{2n}}, (simple.need.w(x, False{}, t, u, hx),
         ((%Equal.sym(Nat, Out.w(u), Out.w(l), out.uses.w(l, d)) : Le(_, 8n+Out.w(r)); last.w.le(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)), {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +c = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Li.le([Out.w(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, c)), Out.w(c), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{15n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{22n}, Li.V{2n}}, (args.one.w(Ma.Op.call_arg{}, x, i, t, c, hx), (call.put.w(Con{y, Nil{}}, f, d, 1n+i, t, r, hy), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +c = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      Li.le([Out.w(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, c)), Out.w(c), List.length(&2, Nt.Exp, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{14n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.P{Li.M{7n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}}}], Li.V{0n}, Li.P{Li.C{8n}, Li.P{Li.M{7n, Li.P{Li.C{3n}, Li.V{2n}}}, Li.V{3n}}}, (args.two.w(Ma.Op.call_arg_two{}, x, y, i, t, c, hx, hy), (call.put.w(Con{z, rest}, f, d, 2n+i, t, r, hr), {==})))

def call.put.top(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.top(Cd.Call.put(es, f, d, i, t, r)), Nat.max(Nat.max(1n+t, 1n+d), Out.top(r))):
  match es:
    case Nil{}:
      +m = Nat.max(1n+t, 1n+d)
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(_, Nat.max(m, Out.top(r)))
      %Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(m, Out.top(r)))
      max.mono(1n+d, m, Out.top(r), Out.top(r), As.max.r(1n+t, 1n+d), K.le.refl(Out.top(r)))
    case Con{+x, Nil{}}:
      +m = Nat.max(1n+t, 1n+d)
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u = Cd.Out.uses(l, d)
      +hu : Le(Out.top(u), Nat.max(m, Out.top(r))) =
        (%Equal.sym(Nat, Out.top(u), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(_, Nat.max(m, Out.top(r)));
         %Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(m, Out.top(r)));
         max.mono(1n+d, m, Out.top(r), Out.top(r), As.max.r(1n+t, 1n+d), K.le.refl(Out.top(r))))
      K.le.trans(Out.top(Cd.Exp.need(x, False{}, t, u)), Nat.max(1n+t, Out.top(u)), Nat.max(m, Out.top(r)),
        simple.need.top(x, False{}, t, u, hx),
        As.max.le(1n+t, Out.top(u), Nat.max(m, Out.top(r)),
          K.le.trans(1n+t, m, Nat.max(m, Out.top(r)), As.max.l(1n+t, 1n+d), As.max.l(m, Out.top(r))), hu))
    case Con{+x, Con{+y, Nil{}}}:
      +m = Nat.max(1n+t, 1n+d)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +c = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      %Equal.sym(Nat, Out.top(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, c)), Out.top(c), args.one.top(Ma.Op.call_arg{}, x, i, t, c, hx)) : Le(_, Nat.max(m, Out.top(r)))
      call.put.top(Con{y, Nil{}}, f, d, 1n+i, t, r, hy)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +m = Nat.max(1n+t, 1n+d)
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +c = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      K.le.trans(Out.top(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, c)), Nat.max(1n+t, Out.top(c)), Nat.max(m, Out.top(r)),
        args.two.top(Ma.Op.call_arg_two{}, x, y, i, t, c, hx, hy),
        As.max.le(1n+t, Out.top(c), Nat.max(m, Out.top(r)),
          K.le.trans(1n+t, m, Nat.max(m, Out.top(r)), As.max.l(1n+t, 1n+d), As.max.l(m, Out.top(r))),
          call.put.top(Con{z, rest}, f, d, 2n+i, t, r, hr)))

def goto.put.w(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +wg: Nat,
  +hes: {ExpsSimple(es) == True{} : Bool},
  hg: @+q: Cd.Out -> Le(Out.w(Cd.Exp.need(g, False{}, t, q)), Nat.add(wg, Out.w(q)))) ->
  Le(Out.w(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(Nat.add(6n, wg), Nat.add(Nat.mul(8n, List.length(&2, Nt.Exp, es)), Out.w(r)))):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      Li.le([Out.w(Cd.Exp.need(g, False{}, t, l)), wg, Out.w(l), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{6n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.P{Li.C{6n}, Li.V{1n}}, Li.P{Li.C{0n}, Li.V{3n}}}, (hg(l), (last.w.one(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), 0n, n, r), {==})))
    case Con{+y, Nil{}}:
      +hy = K.and.l(Simple(y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      Li.le([Out.w(Cd.Exp.need(g, False{}, t, q)), wg, Out.w(q), Out.w(l), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{6n}, Li.V{3n}}},
         Li.F{Li.V{3n}, Li.P{Li.C{8n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.P{Li.C{6n}, Li.V{1n}}, Li.P{Li.C{8n}, Li.V{4n}}}, (hg(q), (simple.need.w(y, False{}, u, l, hy), (last.w.le(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r), {==}))))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Li.le([Out.w(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Out.w(gt), wg, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.P{Li.C{6n}, Li.V{2n}}, Li.P{Li.C{8n}, Li.V{3n}}}}], Li.V{0n}, Li.P{Li.P{Li.C{6n}, Li.V{2n}}, Li.P{Li.C{16n}, Li.V{3n}}}, (args.one.w(Ma.Op.arg{}, x, i, t, gt, hx), (goto.put.w(Con{y, Nil{}}, g, n, 1n+i, t, r, wg, hy, hg), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      Li.le([Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Out.w(gt), wg, List.length(&2, Nt.Exp, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{14n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.P{Li.C{6n}, Li.V{2n}}, Li.P{Li.M{8n, Li.P{Li.C{1n}, Li.V{3n}}}, Li.V{4n}}}}], Li.V{0n}, Li.P{Li.P{Li.C{6n}, Li.V{2n}}, Li.P{Li.M{8n, Li.P{Li.C{3n}, Li.V{3n}}}, Li.V{4n}}}, (args.two.w(Ma.Op.arg_two{}, x, y, i, t, gt, hx, hy), (goto.put.w(Con{z, rest}, g, n, 2n+i, t, r, wg, hr, hg), {==})))

def goto.put.top(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool},
  hg: @+q: Cd.Out -> Le(Out.top(Cd.Exp.need(g, False{}, t, q)), Nat.max(1n+t, Out.top(q)))) ->
  Le(Out.top(Cd.Goto.put(es, g, n, i, t, r)), Nat.max(2n+t, Out.top(r))):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      K.le.trans(Out.top(Cd.Exp.need(g, False{}, t, l)), Nat.max(1n+t, Out.top(l)), Nat.max(2n+t, Out.top(r)),
        hg(l),
        (%Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)) : Le(Nat.max(1n+t, _), Nat.max(2n+t, Out.top(r)));
         max.mono(1n+t, 2n+t, Out.top(r), Out.top(r), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), K.le.refl(Out.top(r)))))
    case Con{+y, Nil{}}:
      +hy = K.and.l(Simple(y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Out.top(q), Nat.max(2n+t, Out.top(r))) =
        K.le.trans(Out.top(q), Nat.max(1n+u, Out.top(l)), Nat.max(2n+t, Out.top(r)),
          simple.need.top(y, False{}, u, l, hy),
          (%Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)) : Le(Nat.max(1n+u, _), Nat.max(2n+t, Out.top(r)));
           max.mono(1n+u, 2n+t, Out.top(r), Out.top(r), exp.next.le(g, False{}, t), K.le.refl(Out.top(r)))))
      K.le.trans(Out.top(Cd.Exp.need(g, False{}, t, q)), Nat.max(1n+t, Out.top(q)), Nat.max(2n+t, Out.top(r)),
        hg(q),
        As.max.le(1n+t, Out.top(q), Nat.max(2n+t, Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Out.top(r))), hq))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      %Equal.sym(Nat, Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Out.top(gt), args.one.top(Ma.Op.arg{}, x, i, t, gt, hx)) : Le(_, Nat.max(2n+t, Out.top(r)))
      goto.put.top(Con{y, Nil{}}, g, n, 1n+i, t, r, hy, hg)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      K.le.trans(Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Nat.max(1n+t, Out.top(gt)), Nat.max(2n+t, Out.top(r)),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, gt, hx, hy),
        As.max.le(1n+t, Out.top(gt), Nat.max(2n+t, Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Out.top(r))),
          goto.put.top(Con{z, rest}, g, n, 2n+i, t, r, hr, hg)))

def exps.need.w(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.w(Cd.Exps.need(es, t, r)), Nat.add(Nat.mul(6n, List.length(&2, Nt.Exp, es)), Out.w(r))):
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+e, +rest}:
      +he = K.and.l(Simple(e), ExpsSimple(rest), hes)
      +hr = K.and.r(Simple(e), ExpsSimple(rest), hes)
      +o1 = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      Li.le([Out.w(Cd.Exp.need(e, False{}, t, o1)), Out.w(o1), List.length(&2, Nt.Exp, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{6n, Li.V{2n}}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{6n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}, (simple.need.w(e, False{}, t, o1, he), (exps.need.w(rest, Cd.Exp.next(e, False{}, t), r, hr), {==})))

def exps.need.top(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.top(Cd.Exps.need(es, t, r)), Nat.max(Nat.add(List.length(&2, Nt.Exp, es), t), Out.top(r))):
  match es:
    case Nil{}:
      As.max.r(t, Out.top(r))
    case Con{+e, +rest}:
      +he = K.and.l(Simple(e), ExpsSimple(rest), hes)
      +hr = K.and.r(Simple(e), ExpsSimple(rest), hes)
      +u = Cd.Exp.next(e, False{}, t)
      +o1 = Cd.Exps.need(rest, u, r)
      +h1 : Le(Nat.add(List.length(&2, Nt.Exp, rest), u), 1n+Nat.add(List.length(&2, Nt.Exp, rest), t)) =
        Li.le([List.length(&2, Nt.Exp, rest), u, t], [Li.F{Li.V{1n}, Li.P{Li.C{1n}, Li.V{2n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{2n}}}, (exp.next.le(e, False{}, t), {==}))
      +ho1 : Le(Out.top(o1), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r))) =
        K.le.trans(Out.top(o1), Nat.max(Nat.add(List.length(&2, Nt.Exp, rest), u), Out.top(r)),
          Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r)),
          exps.need.top(rest, u, r, hr),
          max.mono(Nat.add(List.length(&2, Nt.Exp, rest), u), 1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r), Out.top(r), h1, K.le.refl(Out.top(r))))
      K.le.trans(Out.top(Cd.Exp.need(e, False{}, t, o1)), Nat.max(1n+t, Out.top(o1)),
        Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r)),
        simple.need.top(e, False{}, t, o1, he),
        As.max.le(1n+t, Out.top(o1), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r)),
          K.le.trans(1n+t, 1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r)),
            Li.le([List.length(&2, Nt.Exp, rest), t], Nil{}, Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
            As.max.l(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Out.top(r))), ho1))

def fields.put.w(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Fields.put(es, i, t, r)), Nat.add(Nat.mul(6n, List.length(&2, Nt.Exp, es)), Out.w(r))):
  match es:
    case Nil{}:
      K.le.refl(Out.w(r))
    case Con{+x, Nil{}}:
      put.w.one(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +o1 = Cd.Fields.put(rest, 2n+i, v, r)
      Li.le([Out.w(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, o1)), Out.w(o1), List.length(&2, Nt.Exp, rest), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{6n, Li.V{2n}}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{6n, Li.P{Li.C{2n}, Li.V{2n}}}, Li.V{3n}}, (put.w.le(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, o1), (fields.put.w(rest, 2n+i, v, r), {==})))

def fields.put.top(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Out.top(Cd.Fields.put(es, i, t, r)) == Out.top(r) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      put.top(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      Equal.trans(Nat, Out.top(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r))),
        Out.top(Cd.Fields.put(rest, 2n+i, v, r)), Out.top(r),
        put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r)),
        fields.put.top(rest, 2n+i, v, r))

def cell.fields.two.other.w(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.w(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))), 20n+Out.w(r)):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, i, q), q, simple.need.true(x, i, q, hx)) : Le(Out.w(_), 20n+Out.w(r))
  Li.le([Out.w(q), Out.w(p), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.V{2n}}, (simple.need.w(y, ok, u, p, hy), (put.w.le(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r), {==})))

def cell.fields.two.other.top(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.top(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))), Nat.max(2n+i, Out.top(r))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, i, q), q, simple.need.true(x, i, q, hx)) : Le(Out.top(_), Nat.max(2n+i, Out.top(r)))
  K.le.trans(Out.top(q), Nat.max(1n+u, Out.top(p)), Nat.max(2n+i, Out.top(r)),
    simple.need.top(y, ok, u, p, hy),
    (%Equal.sym(Nat, u, i, simple.next.true(x, i, hx)) : Le(Nat.max(1n+_, Out.top(p)), Nat.max(2n+i, Out.top(r)));
     %Equal.sym(Nat, Out.top(p), Out.top(r), put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Out.top(r)));
     max.mono(1n+i, 2n+i, Out.top(r), Out.top(r), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), K.le.refl(Out.top(r)))))

def cell.fields.two.w(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.w(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)), 20n+Out.w(r)):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      %Equal.sym(Cd.Out, q, p2, simple.need.true(y, u, p2, hy)) : Le(Out.w(Cd.Exp.need(x, False{}, i, _)), 20n+Out.w(r))
      Li.le([Out.w(Cd.Exp.need(x, False{}, i, p2)), Out.w(p2), Out.w(p1), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{8n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.V{3n}}, (simple.need.w(x, False{}, i, p2, hx), (put.w.one(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), 1n, p1), (put.w.le(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r), {==}))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.con{}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.fun{}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.exp{}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)
    case Nt.Cell.frame{}:
      cell.fields.two.other.w(x, y, i, r, hx, hy)

def cell.fields.two.top(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Out.top(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)), Nat.max(2n+i, Out.top(r))):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      %Equal.sym(Cd.Out, q, p2, simple.need.true(y, u, p2, hy)) : Le(Out.top(Cd.Exp.need(x, False{}, i, _)), Nat.max(2n+i, Out.top(r)))
      K.le.trans(Out.top(Cd.Exp.need(x, False{}, i, p2)), Nat.max(1n+i, Out.top(p2)), Nat.max(2n+i, Out.top(r)),
        simple.need.top(x, False{}, i, p2, hx),
        (%Equal.sym(Nat, Out.top(p2), Out.top(p1), put.top(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Out.top(r)));
         %Equal.sym(Nat, Out.top(p1), Out.top(r), put.top(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Out.top(r)));
         max.mono(1n+i, 2n+i, Out.top(r), Out.top(r), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), K.le.refl(Out.top(r)))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.con{}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.fun{}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.exp{}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)
    case Nt.Cell.frame{}:
      cell.fields.two.other.top(x, y, i, r, hx, hy)

def cell.fields.other.eq(es: List<&2, Nt.Exp>, ty: Nt.Cell, +i: Nat, +r: Cd.Out,
  not2: {Nat.is_eq(List.length(&2, Nt.Exp, es), 2n) == False{} : Bool}) ->
  {Cd.Cell.fields(ty, es, i, r) == Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r)) : Cd.Out}:
  match es ty not2:
    case Nil{} Nt.Cell.pair{Bk.Quan.Q0{}} _:
      {==}
    case Nil{} Nt.Cell.pair{Bk.Quan.Q1{}} _:
      {==}
    case Nil{} Nt.Cell.pair{Bk.Quan.Q2{}} _:
      {==}
    case Nil{} Nt.Cell.ctor{_, _} _:
      {==}
    case Nil{} Nt.Cell.con{} _:
      {==}
    case Nil{} Nt.Cell.fun{} _:
      {==}
    case Nil{} Nt.Cell.exp{} _:
      {==}
    case Nil{} Nt.Cell.frame{} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.pair{Bk.Quan.Q0{}} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.pair{Bk.Quan.Q1{}} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.pair{Bk.Quan.Q2{}} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.ctor{_, _} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.con{} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.fun{} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.exp{} _:
      {==}
    case Con{_, Nil{}} Nt.Cell.frame{} _:
      {==}
    case Con{x, Con{y, Nil{}}} _ e:
      K.ft({Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r) == Cd.Exps.need(Con{x, Con{y, Nil{}}}, i, Cd.Fields.put(Con{x, Con{y, Nil{}}}, 0n, i, r)) : Cd.Out}, e)
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.pair{Bk.Quan.Q0{}} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.pair{Bk.Quan.Q1{}} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.pair{Bk.Quan.Q2{}} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.ctor{_, _} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.con{} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.fun{} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.exp{} _:
      {==}
    case Con{_, Con{_, Con{_, _}}} Nt.Cell.frame{} _:
      {==}

def cell.put.w(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.w(Cd.Cell.put(ty, es, n, r)), Nat.add(8n, Nat.add(Nat.mul(12n, List.length(&2, Nt.Exp, es)), Out.w(r)))):
  match es hes:
    case Con{+x, Con{+y, Nil{}}} +h2:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, h2)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, h2))
      Li.le([Out.w(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, n, g)), Out.w(g), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{20n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{32n}, Li.V{2n}}, (cell.fields.two.w(ty, x, y, n, g, hx, hy),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==})))
    case Nil{} _:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, n, g), Cd.Exps.need(Nil{}, n, Cd.Fields.put(Nil{}, 0n, n, g)), cell.fields.other.eq(Nil{}, ty, n, g, {==})) : Le(Out.w(_), 8n+Out.w(r))
      give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
    case Con{+x, Nil{}} h1:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, Cd.Fields.put(es0, 0n, n, g)), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Out.w(_), 20n+Out.w(r))
      +fp = Cd.Fields.put(es0, 0n, n, g)
      Li.le([Out.w(Cd.Exps.need(es0, n, fp)), Out.w(fp), Out.w(g), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{8n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.V{3n}}, (exps.need.w(es0, n, fp, h1), (fields.put.w(es0, 0n, n, g),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}} h3:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +k = List.length(&2, Nt.Exp, es0)
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, Cd.Fields.put(es0, 0n, n, g)), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Out.w(_), Nat.add(8n, Nat.add(Nat.mul(12n, k), Out.w(r))))
      +fp = Cd.Fields.put(es0, 0n, n, g)
      Li.le([Out.w(Cd.Exps.need(es0, n, fp)), Out.w(fp), Out.w(g), k, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.M{6n, Li.V{3n}}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{6n, Li.V{3n}}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{8n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{8n}, Li.P{Li.M{12n, Li.V{3n}}, Li.V{4n}}}, (exps.need.w(es0, n, fp, h3), (fields.put.w(es0, 0n, n, g),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==}))))

def cell.put.top(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Out.top(Cd.Cell.put(ty, es, n, r)), Nat.max(Nat.max(1n+n, Nat.add(List.length(&2, Nt.Exp, es), n)), Out.top(r))):
  match es hes:
    case Con{+x, Con{+y, Nil{}}} +h2:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, h2)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, h2))
      K.le.trans(Out.top(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, n, g)), Nat.max(2n+n, Out.top(g)), Nat.max(Nat.max(1n+n, 2n+n), Out.top(r)),
        cell.fields.two.top(ty, x, y, n, g, hx, hy),
        (%Equal.sym(Nat, Out.top(g), Nat.max(1n+n, Out.top(r)), eg) : Le(Nat.max(2n+n, _), Nat.max(Nat.max(1n+n, 2n+n), Out.top(r)));
         As.max.le(2n+n, Nat.max(1n+n, Out.top(r)), Nat.max(Nat.max(1n+n, 2n+n), Out.top(r)),
           K.le.trans(2n+n, Nat.max(1n+n, 2n+n), Nat.max(Nat.max(1n+n, 2n+n), Out.top(r)), As.max.r(1n+n, 2n+n), As.max.l(Nat.max(1n+n, 2n+n), Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, 2n+n), Out.top(r), Out.top(r), As.max.l(1n+n, 2n+n), K.le.refl(Out.top(r))))))
    case Nil{} _:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, n, g), Cd.Exps.need(Nil{}, n, Cd.Fields.put(Nil{}, 0n, n, g)), cell.fields.other.eq(Nil{}, ty, n, g, {==})) : Le(Out.top(_), Nat.max(Nat.max(1n+n, n), Out.top(r)))
      %Equal.sym(Nat, Out.top(g), Nat.max(1n+n, Out.top(r)), eg) : Le(_, Nat.max(Nat.max(1n+n, n), Out.top(r)))
      max.mono(1n+n, Nat.max(1n+n, n), Out.top(r), Out.top(r), As.max.l(1n+n, n), K.le.refl(Out.top(r)))
    case Con{+x, Nil{}} h1:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +fp = Cd.Fields.put(es0, 0n, n, g)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, fp), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Out.top(_), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)))
      K.le.trans(Out.top(Cd.Exps.need(es0, n, fp)), Nat.max(1n+n, Out.top(fp)), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)),
        exps.need.top(es0, n, fp, h1),
        (%Equal.sym(Nat, Out.top(fp), Out.top(g), fields.put.top(es0, 0n, n, g)) : Le(Nat.max(1n+n, _), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)));
         %Equal.sym(Nat, Out.top(g), Nat.max(1n+n, Out.top(r)), eg) : Le(Nat.max(1n+n, _), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)));
         As.max.le(1n+n, Nat.max(1n+n, Out.top(r)), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)),
           K.le.trans(1n+n, Nat.max(1n+n, 1n+n), Nat.max(Nat.max(1n+n, 1n+n), Out.top(r)), As.max.l(1n+n, 1n+n), As.max.l(Nat.max(1n+n, 1n+n), Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, 1n+n), Out.top(r), Out.top(r), As.max.l(1n+n, 1n+n), K.le.refl(Out.top(r))))))
    case Con{+x, Con{+y, Con{+z, +rest}}} h3:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +k = List.length(&2, Nt.Exp, es0)
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +m0 = Nat.add(3n+List.length(&2, Nt.Exp, rest), n)
      +fp = Cd.Fields.put(es0, 0n, n, g)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, fp), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Out.top(_), Nat.max(Nat.max(1n+n, m0), Out.top(r)))
      K.le.trans(Out.top(Cd.Exps.need(es0, n, fp)), Nat.max(m0, Out.top(fp)), Nat.max(Nat.max(1n+n, m0), Out.top(r)),
        exps.need.top(es0, n, fp, h3),
        (%Equal.sym(Nat, Out.top(fp), Out.top(g), fields.put.top(es0, 0n, n, g)) : Le(Nat.max(m0, _), Nat.max(Nat.max(1n+n, m0), Out.top(r)));
         %Equal.sym(Nat, Out.top(g), Nat.max(1n+n, Out.top(r)), eg) : Le(Nat.max(m0, _), Nat.max(Nat.max(1n+n, m0), Out.top(r)));
         As.max.le(m0, Nat.max(1n+n, Out.top(r)), Nat.max(Nat.max(1n+n, m0), Out.top(r)),
           K.le.trans(m0, Nat.max(1n+n, m0), Nat.max(Nat.max(1n+n, m0), Out.top(r)), As.max.r(1n+n, m0), As.max.l(Nat.max(1n+n, m0), Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, m0), Out.top(r), Out.top(r), As.max.l(1n+n, m0), K.le.refl(Out.top(r))))))

# Select instruction combinators (words + top)
# --------------------------------------------

def load0.put.w(k: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Exp.put(Nt.Exp.load{k, 0n}, d, t, r)), 14n+Out.w(r)):
  match k hk:
    case Nt.Exp.loc{+j} _:
      Li.le([Out.w(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, d, r)), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}}], Li.V{0n}, Li.P{Li.C{14n}, Li.V{1n}}, (give.w.one(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, d, r), {==}))
    case Nt.Exp.imm{+w} _:
      Li.le([Out.w(Cd.Load.put(Cd.Wd.ref(w), 0n, d, r)), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}}], Li.V{0n}, Li.P{Li.C{14n}, Li.V{1n}}, (give.w.le(Ma.Op.load{}, Cd.Wd.ref(w), Cd.Num(0n), d, r), {==}))
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      +o1 = Cd.Load.put(Cd.Ref.local{t}, 0n, d, r)
      Li.le([Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1)), Out.w(o1), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{8n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{14n}, Li.V{2n}}, (simple.put.w(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1, hlt), (give.w.le(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(0n), d, r), {==})))
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.imm{w}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.reg{j}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k0}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.load{x, k0}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.field{k0, x, j}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.field{k0, x, j}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.byte{x, y}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.field{k0, x, i} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k0, x, i}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, 0n}, d, t, r)), 14n+Out.w(r)), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, 0n}, d, t, r)), 14n+Out.w(r)), hf)

def load0.put.top(k: Nt.Exp, +t: Nat, +r: Cd.Out, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Exp.put(Nt.Exp.load{k, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))):
  match k hk:
    case Nt.Exp.loc{+j} _:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, t, r)), Nat.max(1n+t, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, t, r))
    case Nt.Exp.imm{+w} _:
      le.eq(Out.top(Cd.Load.put(Cd.Wd.ref(w), 0n, t, r)), Nat.max(1n+t, Out.top(r)), give.top(Ma.Op.load{}, Cd.Wd.ref(w), Cd.Num(0n), t, r))
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      +o1 = Cd.Load.put(Cd.Ref.local{t}, 0n, t, r)
      K.le.trans(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1)), Nat.max(1n+t, Out.top(o1)), Nat.max(1n+t, Out.top(r)),
        simple.put.top(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1, hlt),
        (%Equal.sym(Nat, Out.top(o1), Nat.max(1n+t, Out.top(r)), give.top(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(0n), t, r)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Out.top(r)));
         As.max.le(1n+t, Nat.max(1n+t, Out.top(r)), Nat.max(1n+t, Out.top(r)), As.max.l(1n+t, Out.top(r)), K.le.refl(Nat.max(1n+t, Out.top(r))))))
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.imm{w}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.reg{j}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k0}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.load{x, k0}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.field{k0, x, j}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.field{k0, x, j}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.byte{x, y}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.field{k0, x, i} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k0, x, i}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, 0n}, t, t, r)), Nat.max(1n+t, Out.top(r))), hf)

def exp.code.need.w(+e: Nt.Exp, +t: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}) ->
  Le(Out.w(Cd.Exp.need(Sl.Exp.code(e), False{}, t, r)), 40n+Out.w(r)):
  +u = Cd.Exp.next(e, True{}, t)
  +ok = Cd.Exp.ok2(e, True{}, t)
  +m = Cd.Exp.put(e, t, t, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.load{e, 0n}, t, t, g)
  +q = Cd.Steps.put(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Sl.Exp.any(), ok)), q, Cd.Exp.put(Sl.Exp.any(), u, u, q))
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, he)) :
    Le(Out.w(Bool.pick(Cd.Out, _, p, Cd.Exp.put(e, t, t, p))), 40n+Out.w(r))
  Li.le([Out.w(q), Out.w(h), Out.w(g), Out.w(m), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{14n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{4n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{6n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{40n}, Li.V{4n}}, (test.steps.w.le(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
     (load0.put.w(e, t, t, g, he),
      (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(r), m)),
       (simple.put.w(e, t, t, r, he), {==})))))

def exp.code.need.top(+e: Nt.Exp, +t: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}) ->
  Le(Out.top(Cd.Exp.need(Sl.Exp.code(e), False{}, t, r)), Nat.max(1n+t, Out.top(r))):
  +u = Cd.Exp.next(e, True{}, t)
  +ok = Cd.Exp.ok2(e, True{}, t)
  +m = Cd.Exp.put(e, t, t, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.load{e, 0n}, t, t, g)
  +q = Cd.Steps.put(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Sl.Exp.any(), ok)), q, Cd.Exp.put(Sl.Exp.any(), u, u, q))
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, he)) :
    Le(Out.top(Bool.pick(Cd.Out, _, p, Cd.Exp.put(e, t, t, p))), Nat.max(1n+t, Out.top(r)))
  %Equal.sym(Nat, Out.top(q), Out.top(h), steps.top(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) :
    Le(_, Nat.max(1n+t, Out.top(r)))
  K.le.trans(Out.top(h), Nat.max(1n+t, Out.top(g)), Nat.max(1n+t, Out.top(r)),
    load0.put.top(e, t, g, he),
    (%Equal.sym(Nat, Out.top(g), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Out.top(r)));
     K.le.trans(Nat.max(1n+t, Out.top(m)), Nat.max(1n+t, Nat.max(1n+t, Out.top(r))), Nat.max(1n+t, Out.top(r)),
       max.mono(1n+t, 1n+t, Out.top(m), Nat.max(1n+t, Out.top(r)), K.le.refl(1n+t), simple.put.top(e, t, t, r, he)),
       As.max.le(1n+t, Nat.max(1n+t, Out.top(r)), Nat.max(1n+t, Out.top(r)), As.max.l(1n+t, Out.top(r)), K.le.refl(Nat.max(1n+t, Out.top(r)))))))

def ins.stuck.w(+n: Nat, +r: Cd.Out) -> Le(Out.w(Cd.Ins.code(Sl.Ins.stuck(), n, r)), 6n+Out.w(r)):
  put.w.one(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 0n, r)

def ins.stuck.top(+n: Nat, +r: Cd.Out) -> {Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)) == Out.top(r) : Nat}:
  put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, r)

def ins.give.w(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Sl.Ins.give(e, k), n, r)), 36n+Out.w(r)):
  goto.put.w([e, k], Nt.Exp.load{k, 0n}, Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r, 14n,
    K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==})),
    +q => load0.put.w(k, n, n, q, hk))

def ins.give.top(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Sl.Ins.give(e, k), n, r)), Nat.max(2n+n, Out.top(r))):
  goto.put.top([e, k], Nt.Exp.load{k, 0n}, Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r,
    K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==})),
    +q => load0.put.top(k, n, q, hk))

def ins.if.simple.w(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +wa: Nat, +wb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Out.w(Cd.Ins.code(a, n, q)), Nat.add(wa, Out.w(q))),
  hb: Le(Out.w(Cd.Ins.code(b, n, r)), Nat.add(wb, Out.w(r)))) ->
  Le(Out.w(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r)), Nat.add(22n, Nat.add(wa, Nat.add(wb, Out.w(r))))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Out.w(_), Nat.add(22n, Nat.add(wa, Nat.add(wb, Out.w(r)))))
  Li.le([Out.w(qy), Out.w(st), Out.w(h), Out.w(m), Out.w(r), wa, wb], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.V{5n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.V{6n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{22n}, Li.P{Li.V{5n}, Li.P{Li.V{6n}, Li.V{4n}}}}, (simple.need.w(y, ok, u, st, hy),
     (test.steps.w.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
      (ha(m), (hb, {==})))))

def ins.if.simple.top(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Out.top(Cd.Ins.code(a, n, q)), Nat.max(ta, Out.top(q))),
  hb: Le(Out.top(Cd.Ins.code(b, n, r)), Nat.max(tb, Out.top(r)))) ->
  Le(Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r)), Nat.max(Nat.max(1n+n, Nat.max(ta, tb)), Out.top(r))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  +M = Nat.max(1n+n, Nat.max(ta, tb))
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Out.top(_), Nat.max(M, Out.top(r)))
  +hh : Le(Out.top(h), Nat.max(M, Out.top(r))) =
    K.le.trans(Out.top(h), Nat.max(ta, Out.top(m)), Nat.max(M, Out.top(r)), ha(m),
      As.max.le(ta, Out.top(m), Nat.max(M, Out.top(r)),
        K.le.trans(ta, M, Nat.max(M, Out.top(r)), K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(1n+n, Nat.max(ta, tb))), As.max.l(M, Out.top(r))),
        K.le.trans(Out.top(m), Nat.max(tb, Out.top(r)), Nat.max(M, Out.top(r)), hb,
          max.mono(tb, M, Out.top(r), Out.top(r), K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(1n+n, Nat.max(ta, tb))), K.le.refl(Out.top(r))))))
  K.le.trans(Out.top(qy), Nat.max(1n+u, Out.top(st)), Nat.max(M, Out.top(r)),
    simple.need.top(y, ok, u, st, hy),
    (%Equal.sym(Nat, u, n, simple.next.true(x, n, hx)) : Le(Nat.max(1n+_, Out.top(st)), Nat.max(M, Out.top(r)));
     %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+n, _), Nat.max(M, Out.top(r)));
     As.max.le(1n+n, Out.top(h), Nat.max(M, Out.top(r)),
       K.le.trans(1n+n, M, Nat.max(M, Out.top(r)), As.max.l(1n+n, Nat.max(ta, tb)), As.max.l(M, Out.top(r))), hh)))

def call.words.simple(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  {ExpsSimple(Sl.Call.words(d, f, x, k)) == True{} : Bool}:
  match d:
    case False{}:
      K.and.i(Simple(f), Simple(x) && (Simple(k) && True{}), hf, K.and.i(Simple(x), Simple(k) && True{}, hx, K.and.i(Simple(k), True{}, hk, {==})))
    case True{}:
      K.and.i(Simple(f), Simple(x) && (Simple(k) && True{}), hf, K.and.i(Simple(x), Simple(k) && True{}, hx, K.and.i(Simple(k), True{}, hk, {==})))

def call.words.len(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp) -> Le(List.length(&2, Nt.Exp, Sl.Call.words(d, f, x, k)), 4n):
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def ins.app.other.w(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, n, r)), 106n+Out.w(r)):
  +es = Sl.Call.words(d, f, x, k)
  hgo : @+q: Cd.Out -> Le(Out.w(Cd.Ins.code(Nt.Ins.goto{Sl.Exp.code(f), es}, n, q)), 78n+Out.w(q)) =
    +q => Li.le([Out.w(Cd.Goto.put(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q)), List.length(&2, Nt.Exp, es), Out.w(q)], [Li.F{Li.V{0n}, Li.P{Li.C{46n}, Li.P{Li.M{8n, Li.V{1n}}, Li.V{2n}}}},
       Li.W{8n, Li.V{1n}, Li.C{4n}}], Li.V{0n}, Li.P{Li.C{78n}, Li.V{2n}}, (goto.put.w(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q, 40n,
         call.words.simple(d, f, x, k, hf, hx, hk), +q0 => exp.code.need.w(f, n, q0, hf)),
       (call.words.len(d, f, x, k), {==})))
  ins.if.simple.w(Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck(), n, r, 78n, 6n, hf, {==}, hgo, ins.stuck.w(n, r))

def ins.app.other.top(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, n, r)), Nat.max(2n+n, Out.top(r))):
  +es = Sl.Call.words(d, f, x, k)
  hgo : @+q: Cd.Out -> Le(Out.top(Cd.Ins.code(Nt.Ins.goto{Sl.Exp.code(f), es}, n, q)), Nat.max(2n+n, Out.top(q))) =
    +q => goto.put.top(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q,
      call.words.simple(d, f, x, k, hf, hx, hk), +q0 => exp.code.need.top(f, n, q0, hf))
  +hst : Le(Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)), Nat.max(2n+n, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)), Out.top(r), ins.stuck.top(n, r)) : Le(_, Nat.max(2n+n, Out.top(r)));
     As.max.r(2n+n, Out.top(r)))
  K.le.trans(Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck()}, n, r)),
    Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Out.top(r)), Nat.max(2n+n, Out.top(r)),
    ins.if.simple.top(Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck(), n, r, 2n+n, 2n+n, hf, {==}, hgo, hst),
    max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Out.top(r), Out.top(r),
      As.max.le(1n+n, Nat.max(2n+n, 2n+n), 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.le(2n+n, 2n+n, 2n+n, K.le.refl(2n+n), K.le.refl(2n+n))),
      K.le.refl(Out.top(r))))

def ins.app.imm.w(w: Nt.Wd, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Sl.Ins.app(d, Nt.Exp.imm{w}, x, k), n, r)), 106n+Out.w(r)):
  match w:
    case Nt.Wd.fun{+g}:
      +f = {Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp}
      +es = Sl.Call.words(d, f, x, k)
      Li.le([Out.w(Cd.Goto.put(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)), List.length(&2, Nt.Exp, es), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{12n}, Li.P{Li.M{8n, Li.V{1n}}, Li.V{2n}}}},
         Li.W{8n, Li.V{1n}, Li.C{4n}}], Li.V{0n}, Li.P{Li.C{106n}, Li.V{2n}}, (goto.put.w(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, 6n,
           call.words.simple(d, f, x, k, {==}, hx, hk), +q0 => simple.need.w(f, False{}, n, q0, {==})),
         (call.words.len(d, f, x, k), {==})))
    case Nt.Wd.ptr{a, b, c, e}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.ptr{a, b, c, e}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.ctor{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.ctor{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.odd{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.odd{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.lab{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.lab{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.rfl{}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.opq{}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.nil{}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.nat{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.nat{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.word{a, b}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.word{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.u32{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.u32{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.exp{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.exp{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.none{}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.hdr{a, b}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.hdr{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.fwd{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.adr{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.num{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.num{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.arr{a, b, c, e}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.arr{a, b, c, e}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.flat{a, b}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.flat{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.slot{a, b}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.slot{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.raw{a}:
      ins.app.other.w(d, Nt.Exp.imm{Nt.Wd.raw{a}}, x, k, n, r, {==}, hx, hk)

def ins.app.imm.top(w: Nt.Wd, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Sl.Ins.app(d, Nt.Exp.imm{w}, x, k), n, r)), Nat.max(2n+n, Out.top(r))):
  match w:
    case Nt.Wd.fun{+g}:
      +f = {Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp}
      +es = Sl.Call.words(d, f, x, k)
      goto.put.top(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r,
        call.words.simple(d, f, x, k, {==}, hx, hk), +q0 => simple.need.top(f, False{}, n, q0, {==}))
    case Nt.Wd.ptr{a, b, c, e}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.ptr{a, b, c, e}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.ctor{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.ctor{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.odd{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.odd{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.lab{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.lab{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.rfl{}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.opq{}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.nil{}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.nat{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.nat{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.word{a, b}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.word{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.u32{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.u32{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.exp{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.exp{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.none{}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.hdr{a, b}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.hdr{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.fwd{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.adr{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.num{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.num{a}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.arr{a, b, c, e}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.arr{a, b, c, e}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.flat{a, b}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.flat{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.slot{a, b}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.slot{a, b}}, x, k, n, r, {==}, hx, hk)
    case Nt.Wd.raw{a}:
      ins.app.other.top(d, Nt.Exp.imm{Nt.Wd.raw{a}}, x, k, n, r, {==}, hx, hk)

def ins.app.w(+d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Sl.Ins.app(d, f, x, k), n, r)), 106n+Out.w(r)):
  match f hf:
    case Nt.Exp.imm{+w} _:
      ins.app.imm.w(w, d, x, k, n, r, hx, hk)
    case Nt.Exp.loc{i} _:
      ins.app.other.w(d, Nt.Exp.loc{i}, x, k, n, r, {==}, hx, hk)
    case Nt.Exp.load{y, i} h0:
      ins.app.other.w(d, Nt.Exp.load{y, i}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.reg{i} h0:
      ins.app.other.w(d, Nt.Exp.reg{i}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.field{a, b, c} h0:
      ins.app.other.w(d, Nt.Exp.field{a, b, c}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.byte{a, b} h0:
      ins.app.other.w(d, Nt.Exp.byte{a, b}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.op{a, b, c} h0:
      ins.app.other.w(d, Nt.Exp.op{a, b, c}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.if{a, b, c, u, v} h0:
      ins.app.other.w(d, Nt.Exp.if{a, b, c, u, v}, x, k, n, r, h0, hx, hk)

def ins.app.top(+d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Sl.Ins.app(d, f, x, k), n, r)), Nat.max(2n+n, Out.top(r))):
  match f hf:
    case Nt.Exp.imm{+w} _:
      ins.app.imm.top(w, d, x, k, n, r, hx, hk)
    case Nt.Exp.loc{i} _:
      ins.app.other.top(d, Nt.Exp.loc{i}, x, k, n, r, {==}, hx, hk)
    case Nt.Exp.load{y, i} h0:
      ins.app.other.top(d, Nt.Exp.load{y, i}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.reg{i} h0:
      ins.app.other.top(d, Nt.Exp.reg{i}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.field{a, b, c} h0:
      ins.app.other.top(d, Nt.Exp.field{a, b, c}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.byte{a, b} h0:
      ins.app.other.top(d, Nt.Exp.byte{a, b}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.op{a, b, c} h0:
      ins.app.other.top(d, Nt.Exp.op{a, b, c}, x, k, n, r, h0, hx, hk)
    case Nt.Exp.if{a, b, c, u, v} h0:
      ins.app.other.top(d, Nt.Exp.if{a, b, c, u, v}, x, k, n, r, h0, hx, hk)

def ins.eval.w(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)), 162n+Out.w(r)):
  +ek = K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==}))
  +h2 : Le(Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)), 104n+Out.w(r)) =
    ins.if.simple.w(Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}, n, r, 62n, 20n, he, {==},
      +q => goto.put.w([e, k], Sl.Exp.code(e), Cd.Word32.k{U32.from_nat(2n)}, 0n, n, q, 40n, ek, +q0 => exp.code.need.w(e, n, q0, he)),
      jump.put.w([e, k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.eval()}}, 0n, n, r, ek))
  ins.if.simple.w(Nt.Test.data{}, e, Sl.Exp.any(), Sl.Ins.give(e, k),
    Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}},
    n, r, 36n, 104n, he, {==}, +q => ins.give.w(e, k, n, q, he, hk), h2)

def ins.eval.top(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)), Nat.max(2n+n, Out.top(r))):
  +ek = K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==}))
  +h20 = ins.if.simple.top(Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]},
    n, r, 2n+n, 2n+n, he, {==},
    +q => goto.put.top([e, k], Sl.Exp.code(e), Cd.Word32.k{U32.from_nat(2n)}, 0n, n, q, ek, +q0 => exp.code.need.top(e, n, q0, he)),
    jump.put.top([e, k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.eval()}}, 0n, n, r, ek))
  +hm2 : Le(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n) =
    As.max.le(1n+n, Nat.max(2n+n, 2n+n), 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.le(2n+n, 2n+n, 2n+n, K.le.refl(2n+n), K.le.refl(2n+n)))
  +h2 : Le(Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)), Nat.max(2n+n, Out.top(r))) =
    K.le.trans(Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)),
      Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Out.top(r)), Nat.max(2n+n, Out.top(r)),
      h20, max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Out.top(r), Out.top(r), hm2, K.le.refl(Out.top(r))))
  K.le.trans(Out.top(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)),
    Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Out.top(r)), Nat.max(2n+n, Out.top(r)),
    ins.if.simple.top(Nt.Test.data{}, e, Sl.Exp.any(), Sl.Ins.give(e, k),
      Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}},
      n, r, 2n+n, 2n+n, he, {==}, +q => ins.give.top(e, k, n, q, he, hk), h2),
    max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Out.top(r), Out.top(r), hm2, K.le.refl(Out.top(r))))

def ins.fix1.w(+o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +rt: Nat, +d: Nt.Ins, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +ha: {Simple(a) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Nt.Ins.fix{o, e, Sl.Exp.any(), a, rt, [e], d}, n, r)), 61n+Out.w(Cd.Ins.code(d, 1n+n, r))):
  +u = Cd.Exp.next(e, True{}, n)
  +ok = Cd.Exp.ok2(e, True{}, n)
  +q = Cd.Ins.code(d, 1n+n, r)
  +ret = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
  +tst = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret)
  +m = Cd.Call.put([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst)
  +g = Cd.Go(Cd.Out.count(q), m)
  +h = Cd.Exp.put(a, n, n, g)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(e, True{}, n, qy), qy, simple.need.true(e, n, qy, he)) : Le(Out.w(_), 61n+Out.w(q))
  Li.le([Out.w(qy), Out.w(st), Out.w(h), Out.w(g), Out.w(m), Out.w(tst), Out.w(ret), Out.w(q)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{6n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{4n}, Li.V{4n}}},
     Li.F{Li.V{4n}, Li.P{Li.C{15n}, Li.V{5n}}},
     Li.F{Li.V{5n}, Li.P{Li.C{8n}, Li.V{6n}}},
     Li.F{Li.V{6n}, Li.P{Li.C{6n}, Li.V{7n}}}], Li.V{0n}, Li.P{Li.C{61n}, Li.V{7n}}, (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
     (test.steps.w.le(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
      (simple.put.w(a, n, n, g, ha),
       (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(q), m)),
        (call.put.w([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst, K.and.i(Simple(e), True{}, he, {==})),
         (test.w.le(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret),
          (put.w.one(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 0n, q), {==}))))))))

def ins.fix1.top(+o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +rt: Nat, +d: Nt.Ins, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +ha: {Simple(a) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Nt.Ins.fix{o, e, Sl.Exp.any(), a, rt, [e], d}, n, r)), Nat.max(1n+n, Out.top(Cd.Ins.code(d, 1n+n, r)))):
  +u = Cd.Exp.next(e, True{}, n)
  +ok = Cd.Exp.ok2(e, True{}, n)
  +q = Cd.Ins.code(d, 1n+n, r)
  +ret = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
  +tst = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret)
  +m = Cd.Call.put([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst)
  +g = Cd.Go(Cd.Out.count(q), m)
  +h = Cd.Exp.put(a, n, n, g)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(e, True{}, n, qy), qy, simple.need.true(e, n, qy, he)) : Le(Out.top(_), Nat.max(1n+n, Out.top(q)))
  +htst : {Out.top(tst) == Out.top(q) : Nat} =
    Equal.trans(Nat, Out.top(tst), Out.top(ret), Out.top(q),
      test.top(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret),
      put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
  +hm : Le(Out.top(m), Nat.max(1n+n, Out.top(q))) =
    K.le.trans(Out.top(m), Nat.max(Nat.max(1n+n, 1n+n), Out.top(tst)), Nat.max(1n+n, Out.top(q)),
      call.put.top([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst, K.and.i(Simple(e), True{}, he, {==})),
      (%Equal.sym(Nat, Out.top(tst), Out.top(q), htst) : Le(Nat.max(Nat.max(1n+n, 1n+n), _), Nat.max(1n+n, Out.top(q)));
       max.mono(Nat.max(1n+n, 1n+n), 1n+n, Out.top(q), Out.top(q), As.max.le(1n+n, 1n+n, 1n+n, K.le.refl(1n+n), K.le.refl(1n+n)), K.le.refl(Out.top(q)))))
  +hh : Le(Out.top(h), Nat.max(1n+n, Out.top(q))) =
    K.le.trans(Out.top(h), Nat.max(1n+n, Out.top(g)), Nat.max(1n+n, Out.top(q)),
      simple.put.top(a, n, n, g, ha),
      (%Equal.sym(Nat, Out.top(g), Out.top(m), go.top(Cd.Out.count(q), m)) : Le(Nat.max(1n+n, _), Nat.max(1n+n, Out.top(q)));
       As.max.le(1n+n, Out.top(m), Nat.max(1n+n, Out.top(q)), As.max.l(1n+n, Out.top(q)), hm)))
  K.le.trans(Out.top(qy), Nat.max(1n+u, Out.top(st)), Nat.max(1n+n, Out.top(q)),
    simple.need.top(Sl.Exp.any(), ok, u, st, {==}),
    (%Equal.sym(Nat, u, n, simple.next.true(e, n, he)) : Le(Nat.max(1n+_, Out.top(st)), Nat.max(1n+n, Out.top(q)));
     %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+n, _), Nat.max(1n+n, Out.top(q)));
     As.max.le(1n+n, Out.top(h), Nat.max(1n+n, Out.top(q)), As.max.l(1n+n, Out.top(q)), hh)))

def exp.flag.put.w(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Exp.put(Sl.Exp.flag(Nt.Exp.loc{l}), d, d, r)), 32n+Out.w(r)):
  +m = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(False{})}}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(True{})}}, d, d, g)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  Li.le([Out.w(st), Out.w(h), Out.w(g), Out.w(m), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{4n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{6n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{32n}, Li.V{4n}}, (test.steps.w.le(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
     (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(True{})}), d, g),
      (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(r), m)),
       (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(False{})}), d, r), {==})))))

def exp.flag.put.top(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.put(Sl.Exp.flag(Nt.Exp.loc{l}), d, d, r)), Nat.max(1n+d, Out.top(r))):
  +m = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(False{})}}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(True{})}}, d, d, g)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Out.top(r)))
  %Equal.sym(Nat, Out.top(h), Nat.max(1n+d, Out.top(g)), give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(True{})}), Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Out.top(r)))
  %Equal.sym(Nat, Out.top(g), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
  %Equal.sym(Nat, Out.top(m), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(False{})}), Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
  As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))

def ins.fields.w(cnt: Nat, +k: List<&2, Word(8n)>, +l: Nat, +i: Nat, +c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Ins.code(Sl.Ins.fields(cnt, k, Nt.Exp.loc{l}, i, c), n, r)), Nat.add(Nat.mul(36n, cnt), Out.w(Cd.Ins.code(c, Nat.add(cnt, n), r)))):
  match cnt:
    case 0n:
      K.le.refl(Out.w(Cd.Ins.code(c, n, r)))
    case 1n+(+p):
      +o1 = Cd.Ins.code(Sl.Ins.fields(p, k, Nt.Exp.loc{l}, 1n+i, c), 1n+n, r)
      +ih = ins.fields.w(p, k, l, 1n+i, c, 1n+n, r)
      +eq : {Nat.add(p, 1n+n) == 1n+Nat.add(p, n) : Nat} = K.add.succ(p, n)
      +ih2 : Le(Out.w(o1), Nat.add(Nat.mul(36n, p), Out.w(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))) =
        (%eq : Le(Out.w(o1), Nat.add(Nat.mul(36n, p), Out.w(Cd.Ins.code(c, _, r)))); ih)
      Li.le([Out.w(Cd.Field.put(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1)), Out.w(o1), p, Out.w(Cd.Ins.code(c, 1n+Nat.add(p, n), r))], [Li.F{Li.V{0n}, Li.P{Li.C{36n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.M{36n, Li.V{2n}}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{36n, Li.P{Li.C{1n}, Li.V{2n}}}, Li.V{3n}}, (field.w.le(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1), (ih2, {==})))

def ins.fields.top(cnt: Nat, +k: List<&2, Word(8n)>, +l: Nat, +i: Nat, +c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Ins.code(Sl.Ins.fields(cnt, k, Nt.Exp.loc{l}, i, c), n, r)), Nat.max(Nat.add(cnt, n), Out.top(Cd.Ins.code(c, Nat.add(cnt, n), r)))):
  match cnt:
    case 0n:
      As.max.r(n, Out.top(Cd.Ins.code(c, n, r)))
    case 1n+(+p):
      +o1 = Cd.Ins.code(Sl.Ins.fields(p, k, Nt.Exp.loc{l}, 1n+i, c), 1n+n, r)
      +eq : {Nat.add(p, 1n+n) == 1n+Nat.add(p, n) : Nat} = K.add.succ(p, n)
      +ih : Le(Out.top(o1), Nat.max(1n+Nat.add(p, n), Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))) =
        (%eq : Le(Out.top(o1), Nat.max(_, Out.top(Cd.Ins.code(c, _, r)))); ins.fields.top(p, k, l, 1n+i, c, 1n+n, r))
      K.le.trans(Out.top(Cd.Field.put(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1)),
        Nat.max(1n+n, Out.top(o1)), Nat.max(1n+Nat.add(p, n), Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
        field.top(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1),
        As.max.le(1n+n, Out.top(o1), Nat.max(1n+Nat.add(p, n), Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
          K.le.trans(1n+n, 1n+Nat.add(p, n), Nat.max(1n+Nat.add(p, n), Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
            Li.le([p, n], Nil{}, Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
            As.max.l(1n+Nat.add(p, n), Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))), ih))

# Tree expressions (Exp.tree, Exp.half) and Arm.ins
# -------------------------------------------------

def exp.tree.put.w(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Exp.put(Sl.Exp.tree(Nt.Exp.loc{l}), d, d, r)), 100n+Out.w(r)):
  +m = Cd.Exp.put(Nt.Exp.loc{l}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +im = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}}, d, d, g)
  +ig = Cd.Go(Cd.Out.count(g), im)
  +ih = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}}, d, d, ig)
  +ist = Cd.Steps.put(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)
  +h = Cd.Give(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  Li.le([Out.w(st), Out.w(h), Out.w(ist), Out.w(ih), Out.w(ig), Out.w(im), Out.w(g), Out.w(m), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{16n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{6n}, Li.V{4n}}},
     Li.F{Li.V{4n}, Li.P{Li.C{4n}, Li.V{5n}}},
     Li.F{Li.V{5n}, Li.P{Li.C{6n}, Li.V{6n}}},
     Li.F{Li.V{6n}, Li.P{Li.C{4n}, Li.V{7n}}},
     Li.F{Li.V{7n}, Li.P{Li.C{6n}, Li.V{8n}}}], Li.V{0n}, Li.P{Li.C{100n}, Li.V{8n}}, (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
     (give.w.one(Ma.Op.count{}, Cd.Ref.local{l}, d, ist),
      (test.steps.w.le(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1})), Cd.Out.count(ih), Cd.Out.count(im), ih),
       (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}), d, ig),
        (le.eq(Out.w(ig), 4n+Out.w(im), go.w(Cd.Out.count(g), im)),
         (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}), d, g),
          (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.local{l}, d, r), {==})))))))))

def exp.tree.put.top(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.put(Sl.Exp.tree(Nt.Exp.loc{l}), d, d, r)), Nat.max(1n+d, Out.top(r))):
  +m = Cd.Exp.put(Nt.Exp.loc{l}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +im = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}}, d, d, g)
  +ig = Cd.Go(Cd.Out.count(g), im)
  +ih = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}}, d, d, ig)
  +ist = Cd.Steps.put(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)
  +h = Cd.Give(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  +em : {Out.top(m) == Nat.max(1n+d, Out.top(r)) : Nat} = give.top(Ma.Op.move{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, r)
  +eg : {Out.top(g) == Nat.max(1n+d, Out.top(r)) : Nat} = Equal.trans(Nat, Out.top(g), Out.top(m), Nat.max(1n+d, Out.top(r)), go.top(Cd.Out.count(r), m), em)
  +eim : Le(Out.top(im), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(im), Nat.max(1n+d, Out.top(g)), give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}), Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(g), Nat.max(1n+d, Out.top(r)), eg) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r)))))
  +eih : Le(Out.top(ih), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(ih), Nat.max(1n+d, Out.top(ig)), give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}), Cd.Ref.any{}, d, ig)) : Le(_, Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(ig), Out.top(im), go.top(Cd.Out.count(g), im)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     As.max.le(1n+d, Out.top(im), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), eim))
  %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Out.top(r)))
  %Equal.sym(Nat, Out.top(h), Nat.max(1n+d, Out.top(ist)), give.top(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)) : Le(_, Nat.max(1n+d, Out.top(r)))
  %Equal.sym(Nat, Out.top(ist), Out.top(ih), steps.top(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
  As.max.le(1n+d, Out.top(ih), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), eih)

def exp.half.put.w(+l: Nat, first: Bool, +d: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Exp.put(Sl.Exp.half(l, first), d, d, r)), 40n+Out.w(r)):
  match first:
    case True{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      Li.le([Out.w(st), Out.w(h), Out.w(g), Out.w(m), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{4n}, Li.V{3n}}},
         Li.F{Li.V{3n}, Li.P{Li.C{6n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{40n}, Li.V{4n}}, (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
         (give.w.one(Ma.Op.left{}, Cd.Ref.local{l}, d, g),
          (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, d, r), {==})))))
    case False{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      Li.le([Out.w(st), Out.w(h), Out.w(g), Out.w(m), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{6n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{4n}, Li.V{3n}}},
         Li.F{Li.V{3n}, Li.P{Li.C{6n}, Li.V{4n}}}], Li.V{0n}, Li.P{Li.C{40n}, Li.V{4n}}, (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
         (give.w.one(Ma.Op.right{}, Cd.Ref.local{l}, d, g),
          (le.eq(Out.w(g), 4n+Out.w(m), go.w(Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, d, r), {==})))))

def exp.half.put.top(+l: Nat, first: Bool, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.put(Sl.Exp.half(l, first), d, d, r)), Nat.max(1n+d, Out.top(r))):
  match first:
    case True{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(h), Nat.max(1n+d, Out.top(g)), give.top(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(g), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(m), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))
    case False{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      %Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(h), Nat.max(1n+d, Out.top(g)), give.top(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(g), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(m), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))

def Tree.w(t: Sl.Tree) -> Nat:
  match t:
    case Sl.Tree.none{}:
      0n
    case _:
      100n

def seen.need.w(t: Sl.Tree, +l: Nat, +n: Nat, +r: Cd.Out) ->
  Le(Out.w(Cd.Exp.need(Sl.Exp.seen(t, Nt.Exp.loc{l}), True{}, n, r)), Nat.add(Tree.w(t), Out.w(r))):
  match t:
    case Sl.Tree.none{}:
      K.le.refl(Out.w(r))
    case Sl.Tree.leaf{}:
      exp.tree.put.w(l, n, r)
    case Sl.Tree.node{}:
      exp.tree.put.w(l, n, r)

def seen.need.top(t: Sl.Tree, +l: Nat, +n: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.need(Sl.Exp.seen(t, Nt.Exp.loc{l}), True{}, n, r)), Nat.max(1n+n, Out.top(r))):
  match t:
    case Sl.Tree.none{}:
      As.max.r(1n+n, Out.top(r))
    case Sl.Tree.leaf{}:
      exp.tree.put.top(l, n, r)
    case Sl.Tree.node{}:
      exp.tree.put.top(l, n, r)

# Fun.of(m, f, n, c) header bounds (words + top)
# ----------------------------------------------

def exp.locs.len(n: Nat, +i: Nat, +es: List<&2, Nt.Exp>) ->
  {List.length(&2, Nt.Exp, Sl.Exp.locs(n, i, es)) == Nat.add(n, List.length(&2, Nt.Exp, es)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, Sl.Exp.locs(p, 1n+i, es)), Nat.add(p, List.length(&2, Nt.Exp, es)), exp.locs.len(p, 1n+i, es))

def fun.of.w(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  Le(Body.len(Cd.Fun.body(Sl.Fun.of(m, f, n, c))), Nat.add(45n, Nat.add(Nat.mul(8n, n), Out.w(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}))))):
  match m:
    case 0n:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.len(Cd.Out.body(o, f, n)), 1n+Out.w(o), out.body.len(o, f, n)) : Le(_, Nat.add(45n, Nat.add(Nat.mul(8n, n), Out.w(o))))
      Li.le([n, Out.w(o)], Nil{}, Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.V{0n}}, Li.V{1n}}}, {==})
    case 1n+(+p):
      +r0 = {Cd.Out{0, n, Nil{}} : Cd.Out}
      +oc = Cd.Ins.code(c, n, r0)
      +es = Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +oh = Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)
      +oo = Cd.Give(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)
      +elen : {List.length(&2, Nt.Exp, es) == Nat.add(n, 2n) : Nat} = exp.locs.len(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +hoh : Le(Out.w(oh), Nat.add(20n, Nat.add(Nat.mul(8n, n), Out.w(oc)))) =
        Li.le([Out.w(oh), n, Out.w(oc)], [Li.F{Li.V{0n}, Li.P{Li.C{4n}, Li.P{Li.M{8n, Li.P{Li.V{1n}, Li.C{2n}}}, Li.V{2n}}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.P{Li.M{8n, Li.V{1n}}, Li.V{2n}}}, ((%elen : Le(Out.w(oh), Nat.add(4n, Nat.add(Nat.mul(8n, _), Out.w(oc))));
            jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc, exp.locs.simple(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], {==}))), {==}))
      %Equal.sym(Nat, Body.len(Cd.Out.body(oo, f, n)), 1n+Out.w(oo), out.body.len(oo, f, n)) : Le(_, Nat.add(45n, Nat.add(Nat.mul(8n, n), Out.w(oc))))
      Li.le([Out.w(oo), Out.w(st), Out.w(oh), n, Out.w(oc)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
         Li.F{Li.V{2n}, Li.P{Li.C{20n}, Li.P{Li.M{8n, Li.V{3n}}, Li.V{4n}}}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.V{3n}}, Li.V{4n}}}, (give.w.le(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st),
         (test.steps.w.le(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}, Cd.Out.count(oh), Cd.Out.count(oc), oh),
          (hoh, {==}))))

def fun.of.top(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  Le(Body.top(Cd.Fun.body(Sl.Fun.of(m, f, n, c))), Nat.max(2n+n, Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})))):
  match m:
    case 0n:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.top(Cd.Out.body(o, f, n)), Out.top(o), out.body.top(o, f, n)) : Le(_, Nat.max(2n+n, Out.top(o)))
      As.max.r(2n+n, Out.top(o))
    case 1n+(+p):
      +r0 = {Cd.Out{0, n, Nil{}} : Cd.Out}
      +oc = Cd.Ins.code(c, n, r0)
      +es = Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +oh = Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)
      +oo = Cd.Give(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)
      %Equal.sym(Nat, Body.top(Cd.Out.body(oo, f, n)), Out.top(oo), out.body.top(oo, f, n)) : Le(_, Nat.max(2n+n, Out.top(oc)))
      %Equal.sym(Nat, Out.top(oo), Nat.max(1n+n, Out.top(st)), give.top(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)) : Le(_, Nat.max(2n+n, Out.top(oc)))
      %Equal.sym(Nat, Out.top(st), Out.top(oh), steps.top(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)) : Le(Nat.max(1n+n, _), Nat.max(2n+n, Out.top(oc)))
      As.max.le(1n+n, Out.top(oh), Nat.max(2n+n, Out.top(oc)),
        K.le.trans(1n+n, 2n+n, Nat.max(2n+n, Out.top(oc)), K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.l(2n+n, Out.top(oc))),
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc, exp.locs.simple(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], {==})))

# Section 3: SymMatch, EnvMatch, Flat/Select structural lemmas, code.self_top
# ---------------------------------------------------------------------------

def Flat.c(r: Fa.Flat) -> Fl.Code:
  match r:
    case Fa.Flat{c, _, _}:
      c

def Flat.bs(r: Fa.Flat) -> List<&2, Fl.Block>:
  match r:
    case Fa.Flat{_, bs, _}:
      bs

def Gen.c(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}:
      c

def gen.with.c(g: Sl.Gen, +m: Nat, f: Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.with(g, m, f)) == f(Gen.c(g)) : Nt.Ins}:
  match g:
    case Sl.Gen{_, _}:
      {==}

def gen.or.c(g: Sl.Gen, h: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.or(g, h, f)) == f(Gen.c(g), Gen.c(h)) : Nt.Ins}:
  match g h:
    case Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

def gen.or3.c(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.c(Sl.Gen.or3(g, h, i, f)) == f(Gen.c(g), Gen.c(h), Gen.c(i)) : Nt.Ins}:
  match g h i:
    case Sl.Gen{_, _} Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

def atom.exps.len(+senv: Sl.Env, as: List<&2, Fl.Atom>) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, rest)), List.length(&2, Fl.Atom, rest), atom.exps.len(senv, rest))

def mul.zero(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def Env.n(env: Sl.Env) -> Nat:
  match env:
    case Sl.Env{n, _}:
      n

def Blocks.w(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(b))), Blocks.w(rest))

def Blocks.top0(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(b))), Blocks.top0(rest))

def blocks.w.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>) ->
  {Blocks.w(List.append(&2, Fl.Block, as, bs)) == Nat.add(Blocks.w(as), Blocks.w(bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nat,
        Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(List.append(&2, Fl.Block, rest, bs))),
        Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Nat.add(Blocks.w(rest), Blocks.w(bs))),
        Nat.add(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest)), Blocks.w(bs)),
        Equal.cong(Nat, Nat, k => Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), k),
          Blocks.w(List.append(&2, Fl.Block, rest, bs)), Nat.add(Blocks.w(rest), Blocks.w(bs)), blocks.w.app(rest, bs)),
        Equal.sym(Nat, Nat.add(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest)), Blocks.w(bs)),
          Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Nat.add(Blocks.w(rest), Blocks.w(bs))),
          K.add.assoc(Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest), Blocks.w(bs))))

def blocks.w.rev(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>) ->
  {Blocks.w(Fa.Blocks.rev(bs, r)) == Nat.add(Blocks.w(bs), Blocks.w(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +w = Body.len(Cd.Fun.body(Sl.Block.fun(b)))
      Equal.trans(Nat,
        Blocks.w(Fa.Blocks.rev(rest, Con{b, r})),
        Nat.add(Blocks.w(rest), Nat.add(w, Blocks.w(r))),
        Nat.add(Nat.add(w, Blocks.w(rest)), Blocks.w(r)),
        blocks.w.rev(rest, Con{b, r}),
        Equal.trans(Nat, Nat.add(Blocks.w(rest), Nat.add(w, Blocks.w(r))),
          Nat.add(Nat.add(Blocks.w(rest), w), Blocks.w(r)),
          Nat.add(Nat.add(w, Blocks.w(rest)), Blocks.w(r)),
          Equal.sym(Nat, Nat.add(Nat.add(Blocks.w(rest), w), Blocks.w(r)), Nat.add(Blocks.w(rest), Nat.add(w, Blocks.w(r))), K.add.assoc(Blocks.w(rest), w, Blocks.w(r))),
          Equal.cong(Nat, Nat, k => Nat.add(k, Blocks.w(r)), Nat.add(Blocks.w(rest), w), Nat.add(w, Blocks.w(rest)), K.add.comm(Blocks.w(rest), w))))

def MaxIs(+a: Nat, +b: Nat) -> Data:
  Sigma<&2, &2, Bool, k => {Nat.max(a, b) == Bool.pick(Nat, k, a, b) : Nat}>

def max.is.step.go(k: Bool, +x: Nat, +y: Nat, e: {Nat.max(x, y) == Bool.pick(Nat, k, x, y) : Nat}) -> MaxIs(1n+x, 1n+y):
  match k e:
    case True{} e0:
      (True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.max(x, y), x, e0))
    case False{} e0:
      (False{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.max(x, y), y, e0))

def max.is.step(+x: Nat, +y: Nat, h: MaxIs(x, y)) -> MaxIs(1n+x, 1n+y):
  (k, e) = h
  max.is.step.go(k, x, y, e)

def max.is(a: Nat, b: Nat) -> MaxIs(a, b):
  match a b:
    case 0n _:
      (False{}, {==})
    case 1n+_ 0n:
      (True{}, {==})
    case 1n+(+x) 1n+(+y):
      max.is.step(x, y, max.is(x, y))

def max.elim.go2(-P: Nat -> Data, k: Bool, +a: Nat, +b: Nat, e: {Nat.max(a, b) == Bool.pick(Nat, k, a, b) : Nat}, ha: P(a), hb: P(b)) -> P(Nat.max(a, b)):
  match k e:
    case True{} e0:
      %Equal.sym(Nat, Nat.max(a, b), a, e0) : P(_)
      ha
    case False{} e0:
      %Equal.sym(Nat, Nat.max(a, b), b, e0) : P(_)
      hb

def max.elim.go(-P: Nat -> Data, +a: Nat, +b: Nat, h: MaxIs(a, b), ha: P(a), hb: P(b)) -> P(Nat.max(a, b)):
  (k, e) = h
  max.elim.go2(P, k, a, b, e, ha, hb)

def max.elim(-P: Nat -> Data, +a: Nat, +b: Nat, ha: P(a), hb: P(b)) -> P(Nat.max(a, b)):
  max.elim.go(P, a, b, max.is(a, b), ha, hb)

def mul16.max.le(+a: Nat, +b: Nat, +m: Nat, ha: Le(Nat.mul(16n, a), m), hb: Le(Nat.mul(16n, b), m)) ->
  Le(Nat.mul(16n, Nat.max(a, b)), m):
  max.elim(k => Le(Nat.mul(16n, k), m), a, b, ha, hb)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.self(p)

def env.snoc.at(env: Sl.Env, +e: Nt.Exp, +n: Nat, hn: {Env.n(env) == n : Nat}) ->
  {Sl.Env.at(Sl.Env.snoc(env, e), n) == e : Nt.Exp}:
  match env hn:
    case Sl.Env{+n0, +es} he:
      %Equal.sym(Nat, n0, n, he) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, Nat.sub(_, n))) == e : Nt.Exp}
      %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.self(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
      {==}

def env.snoc.n(env: Sl.Env, -e: Nt.Exp) -> {Env.n(Sl.Env.snoc(env, e)) == 1n+Env.n(env) : Nat}:
  match env:
    case Sl.Env{_, _}:
      {==}

def env.with.n(es: List<&2, Nt.Exp>, +env: Sl.Env) ->
  {Env.n(Sl.Env.with(es, env)) == Nat.add(List.length(&2, Nt.Exp, es), Env.n(env)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.trans(Nat, Env.n(Sl.Env.with(rest, Sl.Env.snoc(env, e))),
        Nat.add(List.length(&2, Nt.Exp, rest), Env.n(Sl.Env.snoc(env, e))),
        1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)),
        env.with.n(rest, Sl.Env.snoc(env, e)),
        Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, rest), Env.n(Sl.Env.snoc(env, e))),
          Nat.add(List.length(&2, Nt.Exp, rest), 1n+Env.n(env)),
          1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)),
          Equal.cong(Nat, Nat, k => Nat.add(List.length(&2, Nt.Exp, rest), k), Env.n(Sl.Env.snoc(env, e)), 1n+Env.n(env), env.snoc.n(env, e)),
          K.add.succ(List.length(&2, Nt.Exp, rest), Env.n(env))))

def exp.loads.len(n: Nat, +l: Nat, +i: Nat) ->
  {List.length(&2, Nt.Exp, Sl.Exp.loads(n, l, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, 1n+i)), p, exp.loads.len(p, l, 1n+i))

def env.snoc.simple(env: Sl.Env, +e: Nt.Exp, henv: {ExpsSimple(Env.es(env)) == True{} : Bool}, he: {Simple(e) == True{} : Bool}) ->
  {ExpsSimple(Env.es(Sl.Env.snoc(env, e))) == True{} : Bool}:
  match env henv:
    case Sl.Env{_, +es} h0:
      K.and.i(Simple(e), ExpsSimple(es), he, h0)

# SymMatch and EnvMatch
# ---------------------

def SymMatch(k: By.Know, s: Fa.Sym) -> Data:
  match k s:
    case By.Know.at{w} Fa.Sym.atom{Fl.Atom.loc{_}}:
      Le(2n, w)
    case By.Know.list{a, b} Fa.Sym.list{_, x, y}:
      K.P2(SymMatch(a, x), SymMatch(b, y))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}}:
      Unit
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}:
      Unit
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{_}}:
      Unit
    case _ _:
      Empty

def sym.price.ge2(k: By.Know, s: Fa.Sym, +r: Nat, hr: Le(1n, r), h: SymMatch(k, s)) ->
  Le(2n, By.Price(k, r)):
  match k s h:
    case By.Know.at{w} Fa.Sym.atom{Fl.Atom.loc{_}} hw:
      hw
    case By.Know.list{_, _} Fa.Sym.list{_, _, _} _:
      hr
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} _:
      {==}
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{_}} _:
      {==}
    case By.Know.at{+w} Fa.Sym.atom{Fl.Atom.imm{_}} e:
      Empty.absurd(Le(2n, w), e)
    case By.Know.at{+w} Fa.Sym.list{_, _, _} e:
      Empty.absurd(Le(2n, w), e)
    case By.Know.list{_, _} Fa.Sym.atom{_} e:
      Empty.absurd(Le(2n, 1n+r), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}} e:
      Empty.absurd(Le(2n, 8n), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}} _:
      {==}
    case By.Know.lab{} Fa.Sym.list{_, _, _} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}} _:
      {==}
    case By.Know.nil{} Fa.Sym.list{_, _, _} _:
      {==}
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}} _:
      {==}
    case By.Know.imm{} Fa.Sym.list{_, _, _} _:
      {==}

def Rel(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>) -> Data:
  match kn xs:
    case Nil{} Nil{}:
      Unit
    case Con{k, kr} Con{s, sr}:
      K.P2(SymMatch(k, s), Rel(kr, sr))
    case _ _:
      Empty

def EnvMatch(+fenv: Fa.Env(), +kn: List<&2, By.Know>) -> Data:
  Sigma<&2, &2, List<&2, Fa.Sym>, xs => K.P2({fenv == L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)) : Fa.Env()}, Rel(kn, xs))>

def rel.app(kn1: List<&2, By.Know>, xs1: List<&2, Fa.Sym>, -kn2: List<&2, By.Know>, -xs2: List<&2, Fa.Sym>,
  h1: Rel(kn1, xs1), h2: Rel(kn2, xs2)) -> Rel(List.append(&2, By.Know, kn1, kn2), List.append(&2, Fa.Sym, xs1, xs2)):
  match kn1 xs1 h1:
    case Nil{} Nil{} _:
      h2
    case Con{_, +kr} Con{_, +sr} Tuple{a, b}:
      (a, rel.app(kr, sr, kn2, xs2, b, h2))
    case Nil{} Con{+s, +sr} e:
      Empty.absurd(Rel(kn2, List.append(&2, Fa.Sym, Con{s, sr}, xs2)), e)
    case Con{+k, +kr} Nil{} e:
      Empty.absurd(Rel(List.append(&2, By.Know, Con{k, kr}, kn2), xs2), e)

def rel.get(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, i: Nat, h: Rel(kn, xs)) ->
  SymMatch(By.Know.or(List.get(&2, By.Know, kn, i)), L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{}))):
  match kn xs i h:
    case Nil{} Nil{} 0n _:
      Unit{}
    case Nil{} Nil{} 1n+_ _:
      Unit{}
    case Con{_, _} Con{_, _} 0n Tuple{a, _}:
      a
    case Con{_, +kr} Con{_, +sr} 1n+p Tuple{_, b}:
      rel.get(kr, sr, p, b)
    case Nil{} Con{+s, _} 0n e:
      Empty.absurd(SymMatch(By.Know.imm{}, s), e)
    case Nil{} Con{_, +sr} 1n+(+p) e:
      Empty.absurd(SymMatch(By.Know.imm{}, L.get(Fa.Sym, sr, p, Fa.Sym.imm(Fl.Val.nil{}))), e)
    case Con{+k, _} Nil{} 0n e:
      Empty.absurd(SymMatch(k, Fa.Sym.imm(Fl.Val.nil{})), e)
    case Con{_, +kr} Nil{} 1n+(+p) e:
      Empty.absurd(SymMatch(By.Know.or(List.get(&2, By.Know, kr, p)), Fa.Sym.imm(Fl.Val.nil{})), e)

def env.sym.match(+fenv: Fa.Env(), +kn: List<&2, By.Know>, a: Cd0.Atom, he: EnvMatch(fenv, kn)) ->
  SymMatch(By.Atom.know(a, kn), Fa.Env.sym(fenv, a)):
  match a:
    case Cd0.Atom.loc{+i}:
      (+xs, (ef, hr)) = he
      +eq : {Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})) == L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})) : Fa.Sym} =
        Equal.trans(Fa.Sym,
          Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})),
          Lv.Levels.at(Fa.Sym, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), i, Fa.Sym.imm(Fl.Val.nil{})),
          L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})),
          Equal.cong(Fa.Env(), Fa.Sym, e => Lv.Levels.at(Fa.Sym, e, i, Fa.Sym.imm(Fl.Val.nil{})), fenv, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), ef),
          L.list.at(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})))
      %Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), L.get(Fa.Sym, xs, i, Fa.Sym.imm(Fl.Val.nil{})), eq) : SymMatch(By.Know.or(List.get(&2, By.Know, kn, i)), _)
      rel.get(kn, xs, i, hr)
    case Cd0.Atom.lab{_}:
      Unit{}
    case Cd0.Atom.nil{}:
      Unit{}
    case Cd0.Atom.rfl{}:
      Unit{}
    case Cd0.Atom.opq{}:
      Unit{}
    case Cd0.Atom.glo{_}:
      Unit{}
    case Cd0.Atom.bad{}:
      Unit{}

def atom.price.ge2(+fenv: Fa.Env(), +kn: List<&2, By.Know>, +a: Cd0.Atom, +r: Nat, hr: Le(1n, r), he: EnvMatch(fenv, kn)) ->
  Le(2n, By.Atom.price(a, kn, r)):
  sym.price.ge2(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), r, hr, env.sym.match(fenv, kn, a, he))

def env.match.push(+fenv: Fa.Env(), +kn: List<&2, By.Know>, +k: By.Know, +s: Fa.Sym, he: EnvMatch(fenv, kn), hs: SymMatch(k, s)) ->
  EnvMatch(Fa.Env.push(fenv, s), By.Env.with(kn, [k])):
  (+xs, (ef, hr)) = he
  +eq = Equal.trans(Fa.Env(),
    Fa.Env.push(fenv, s),
    Fa.Env.push(L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), s),
    L.pushes(Fa.Sym, List.append(&2, Fa.Sym, xs, [s]), Lv.Levels.none(Fa.Sym)),
    Equal.cong(Fa.Env(), Fa.Env(), e => Fa.Env.push(e, s), fenv, L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), ef),
    Equal.sym(Fa.Env(), L.pushes(Fa.Sym, List.append(&2, Fa.Sym, xs, [s]), Lv.Levels.none(Fa.Sym)), Fa.Env.push(L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym)), s), L.pushes.app(Fa.Sym, xs, [s], Lv.Levels.none(Fa.Sym))))
  (List.append(&2, Fa.Sym, xs, [s]), (eq, rel.app(kn, xs, [k], [s], hr, (hs, Unit{}))))

def env.match.loads(n: Nat, +i: Nat, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +r: Nat, +hr: Le(1n, r), he: EnvMatch(fenv, kn)) ->
  EnvMatch(Fa.Env.levels(n, i, fenv), By.Env.with(kn, By.Loads.know(n, r))):
  match n:
    case 0n:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, kn, Nil{}), kn, K.app.nil(By.Know, kn)) : EnvMatch(fenv, _)
      he
    case 1n+(+p):
      +he1 = env.match.push(fenv, kn, By.Know.load(r), Fa.Sym.atom{Fl.Atom.loc{i}}, he, {==})
      +eq : {List.append(&2, By.Know, By.Env.with(kn, [By.Know.load(r)]), By.Loads.know(p, r)) == By.Env.with(kn, Con{By.Know.load(r), By.Loads.know(p, r)}) : List<&2, By.Know>} =
        K.app.assoc(By.Know, kn, [By.Know.load(r)], By.Loads.know(p, r))
      %eq : EnvMatch(Fa.Env.levels(p, 1n+i, Fa.Env.level(fenv, i)), _)
      env.match.loads(p, 1n+i, Fa.Env.level(fenv, i), By.Env.with(kn, [By.Know.load(r)]), r, hr, he1)

def env.match.cut.go(as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +nf: Fa.Env(), +nk: List<&2, By.Know>,
  +he: EnvMatch(fenv, kn), hn: EnvMatch(nf, nk)) ->
  EnvMatch(Fa.Env.cut(as, fenv, nf), By.Env.with(nk, By.Atoms.know(as, kn))):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, nk, Nil{}), nk, K.app.nil(By.Know, nk)) : EnvMatch(nf, _)
      hn
    case Con{+a, +rest}:
      +hn1 = env.match.push(nf, nk, By.Atom.know(a, kn), Fa.Env.sym(fenv, a), hn, env.sym.match(fenv, kn, a, he))
      +eq : {By.Env.with(By.Env.with(nk, [By.Atom.know(a, kn)]), By.Atoms.know(rest, kn)) == By.Env.with(nk, Con{By.Atom.know(a, kn), By.Atoms.know(rest, kn)}) : List<&2, By.Know>} =
        K.app.assoc(By.Know, nk, [By.Atom.know(a, kn)], By.Atoms.know(rest, kn))
      %eq : EnvMatch(Fa.Env.cut(rest, fenv, Fa.Env.push(nf, Fa.Env.sym(fenv, a))), _)
      env.match.cut.go(rest, fenv, kn, Fa.Env.push(nf, Fa.Env.sym(fenv, a)), By.Env.with(nk, [By.Atom.know(a, kn)]), he, hn1)

def env.match.cut(+as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, he: EnvMatch(fenv, kn)) ->
  EnvMatch(Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kn)):
  env.match.cut.go(as, fenv, kn, Lv.Levels.none(Fa.Sym), Nil{}, he, (Nil{}, ({==}, Unit{})))

def atoms.syms(as: List<&2, Fl.Atom>) -> List<&2, Fa.Sym>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Fa.Sym.atom{a}, atoms.syms(rest)}

def env.with.pushes(as: List<&2, Fl.Atom>, +e: Fa.Env()) ->
  {Fa.Env.with(as, e) == L.pushes(Fa.Sym, atoms.syms(as), e) : Fa.Env()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      env.with.pushes(rest, Fa.Env.push(e, Fa.Sym.atom{a}))

def env.of.match(+as: List<&2, Fl.Atom>, +kn: List<&2, By.Know>, hr: Rel(kn, atoms.syms(as))) ->
  EnvMatch(Fa.Env.of(as), kn):
  (atoms.syms(as), (env.with.pushes(as, Lv.Levels.none(Fa.Sym)), hr))

# Caps matching
# -------------

def Caps.as(c: Fa.Caps) -> List<&2, Fl.Atom>:
  match c:
    case Fa.Caps{as, _}:
      as

def Caps.env(c: Fa.Caps) -> List<&2, Fl.Atom>:
  match c:
    case Fa.Caps{_, env}:
      env

def caps.con.as(a: Fl.Atom, l: Fl.Atom, r: Fa.Caps) -> {Caps.as(Fa.Caps.con(a, l, r)) == Con{a, Caps.as(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}:
      {==}

def caps.con.env(a: Fl.Atom, l: Fl.Atom, r: Fa.Caps) -> {Caps.env(Fa.Caps.con(a, l, r)) == Con{l, Caps.env(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}:
      {==}

def caps.known.as(a: Fl.Atom, r: Fa.Caps) -> {Caps.as(Fa.Caps.known(a, r)) == Caps.as(r) : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}:
      {==}

def caps.known.env(a: Fl.Atom, r: Fa.Caps) -> {Caps.env(Fa.Caps.known(a, r)) == Con{a, Caps.env(r)} : List<&2, Fl.Atom>}:
  match r:
    case Fa.Caps{_, _}:
      {==}

def CapsOk(+as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>) -> Data:
  +c = Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last)
  +xs = By.Atoms.know(as, kn)
  K.P2({List.length(&2, Fl.Atom, Caps.as(c)) == By.Caps.count(xs) : Nat},
    K.P2(Rel(By.Caps.know(xs, klast), atoms.syms(Caps.env(c))),
      K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(c))), Nat.mul(4n, By.Caps.cost(xs, 1n, 2n))),
        Le(List.length(&2, Fl.Atom, Caps.as(c)), List.length(&2, Cd0.Atom, as)))))

def caps.step.loc(+a: Cd0.Atom, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>, +loc: Nat, +k: By.Know,
  +ek: {By.Atom.know(a, kn) == k : By.Know},
  +ea: {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom},
  +ecnt: {By.Caps.count(Con{k, By.Atoms.know(rest, kn)}) == 1n+By.Caps.count(By.Atoms.know(rest, kn)) : Nat},
  +eknow: {By.Caps.know(Con{k, By.Atoms.know(rest, kn)}, klast) == Con{By.Know.at{6n}, By.Caps.know(By.Atoms.know(rest, kn), klast)} : List<&2, By.Know>},
  +ecost: Le(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)), By.Caps.cost(Con{k, By.Atoms.know(rest, kn)}, 1n, 2n)),
  ih: CapsOk(rest, fenv, kn, 1n+i, last, klast)) ->
  CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  (hlen, (hrel, (hw, hle))) = ih
  +rc = Fa.Caps.of(Fa.Atoms.flat(fenv, rest), 1n+i, last)
  +xs = By.Atoms.know(rest, kn)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(fenv, a), Fl.Atom.loc{loc}, ea) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))) == By.Caps.count(Con{By.Atom.know(a, kn), xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{By.Atom.know(a, kn), xs}, klast), atoms.syms(Caps.env(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))), Nat.mul(4n, By.Caps.cost(Con{By.Atom.know(a, kn), xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(By.Know, By.Atom.know(a, kn), k, ek) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc))) == By.Caps.count(Con{_, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{_, xs}, klast), atoms.syms(Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))), Nat.mul(4n, By.Caps.cost(Con{_, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc))), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.as(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)), Con{Fl.Atom.loc{loc}, Caps.as(rc)}, caps.con.as(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)) :
    K.P2({List.length(&2, Fl.Atom, _) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, _)), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, _), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.env(Fa.Caps.con(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)), Con{Fl.Atom.loc{i}, Caps.env(rc)}, caps.con.env(Fl.Atom.loc{loc}, Fl.Atom.loc{i}, rc)) :
    K.P2({1n+List.length(&2, Fl.Atom, Caps.as(rc)) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(_)),
        K.P2(Le(Nat.mul(14n, 1n+List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(1n+List.length(&2, Fl.Atom, Caps.as(rc)), 1n+List.length(&2, Cd0.Atom, rest)))))
  (Equal.trans(Nat, 1n+List.length(&2, Fl.Atom, Caps.as(rc)), 1n+By.Caps.count(xs), By.Caps.count(Con{k, xs}),
     Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.count(xs), hlen),
     Equal.sym(Nat, By.Caps.count(Con{k, xs}), 1n+By.Caps.count(xs), ecnt)),
   ((%Equal.sym(List<&2, By.Know>, By.Caps.know(Con{k, xs}, klast), Con{By.Know.at{6n}, By.Caps.know(xs, klast)}, eknow) : Rel(_, Con{Fa.Sym.atom{Fl.Atom.loc{i}}, atoms.syms(Caps.env(rc))});
     ({==}, hrel)),
    (Li.le([List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.cost(xs, 1n, 2n), By.Caps.cost(Con{k, xs}, 1n, 2n)], [Li.F{Li.M{14n, Li.V{0n}}, Li.M{4n, Li.V{1n}}},
        Li.W{4n, Li.P{Li.C{9n}, Li.V{1n}}, Li.V{2n}}], Li.M{14n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.M{4n, Li.V{2n}}, (hw, (ecost, {==}))),
     hle)))

def caps.step.imm(+a: Cd0.Atom, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>, +v: Fl.Val, +k: By.Know,
  +ek: {By.Atom.know(a, kn) == k : By.Know},
  +ea: {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{v} : Fl.Atom},
  hs: SymMatch(k, Fa.Sym.atom{Fl.Atom.imm{v}}),
  +ecnt: {By.Caps.count(Con{k, By.Atoms.know(rest, kn)}) == By.Caps.count(By.Atoms.know(rest, kn)) : Nat},
  +eknow: {By.Caps.know(Con{k, By.Atoms.know(rest, kn)}, klast) == Con{k, By.Caps.know(By.Atoms.know(rest, kn), klast)} : List<&2, By.Know>},
  +ecost: {By.Caps.cost(Con{k, By.Atoms.know(rest, kn)}, 1n, 2n) == By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n) : Nat},
  ih: CapsOk(rest, fenv, kn, i, last, klast)) ->
  CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  (hlen, (hrel, (hw, hle))) = ih
  +rc = Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last)
  +xs = By.Atoms.know(rest, kn)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(fenv, a), Fl.Atom.imm{v}, ea) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))) == By.Caps.count(Con{By.Atom.know(a, kn), xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{By.Atom.know(a, kn), xs}, klast), atoms.syms(Caps.env(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last)))), Nat.mul(4n, By.Caps.cost(Con{By.Atom.know(a, kn), xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Con{_, Fa.Atoms.flat(fenv, rest)}, i, last))), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(By.Know, By.Atom.know(a, kn), k, ek) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc))) == By.Caps.count(Con{_, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{_, xs}, klast), atoms.syms(Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc)))), Nat.mul(4n, By.Caps.cost(Con{_, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc))), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.as(Fa.Caps.known(Fl.Atom.imm{v}, rc)), Caps.as(rc), caps.known.as(Fl.Atom.imm{v}, rc)) :
    K.P2({List.length(&2, Fl.Atom, _) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)))),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, _)), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, _), 1n+List.length(&2, Cd0.Atom, rest)))))
  %Equal.sym(List<&2, Fl.Atom>, Caps.env(Fa.Caps.known(Fl.Atom.imm{v}, rc)), Con{Fl.Atom.imm{v}, Caps.env(rc)}, caps.known.env(Fl.Atom.imm{v}, rc)) :
    K.P2({List.length(&2, Fl.Atom, Caps.as(rc)) == By.Caps.count(Con{k, xs}) : Nat},
      K.P2(Rel(By.Caps.know(Con{k, xs}, klast), atoms.syms(_)),
        K.P2(Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, By.Caps.cost(Con{k, xs}, 1n, 2n))),
          Le(List.length(&2, Fl.Atom, Caps.as(rc)), 1n+List.length(&2, Cd0.Atom, rest)))))
  (Equal.trans(Nat, List.length(&2, Fl.Atom, Caps.as(rc)), By.Caps.count(xs), By.Caps.count(Con{k, xs}),
     hlen, Equal.sym(Nat, By.Caps.count(Con{k, xs}), By.Caps.count(xs), ecnt)),
   ((%Equal.sym(List<&2, By.Know>, By.Caps.know(Con{k, xs}, klast), Con{k, By.Caps.know(xs, klast)}, eknow) : Rel(_, Con{Fa.Sym.atom{Fl.Atom.imm{v}}, atoms.syms(Caps.env(rc))});
     (hs, hrel)),
    ((%Equal.sym(Nat, By.Caps.cost(Con{k, xs}, 1n, 2n), By.Caps.cost(xs, 1n, 2n), ecost) : Le(Nat.mul(14n, List.length(&2, Fl.Atom, Caps.as(rc))), Nat.mul(4n, _)); hw),
     K.le.succ(List.length(&2, Fl.Atom, Caps.as(rc)), List.length(&2, Cd0.Atom, rest), hle))))

def caps.step(k: By.Know, s: Fa.Sym, +a: Cd0.Atom, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +ek: {By.Atom.know(a, kn) == k : By.Know},
  +es: {Fa.Env.sym(fenv, a) == s : Fa.Sym},
  hs: SymMatch(k, s),
  ih0: CapsOk(rest, fenv, kn, i, last, klast),
  ih1: CapsOk(rest, fenv, kn, 1n+i, last, klast)) ->
  CapsOk(Con{a, rest}, fenv, kn, i, last, klast):
  match k s hs ek es:
    case By.Know.at{+w} Fa.Sym.atom{Fl.Atom.loc{+loc}} hw ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.loc{loc}}, es0)
      +ecost : Le(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)), Nat.add(7n, Nat.add(w, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)))) =
        Li.le([w, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n)], [Li.F{Li.C{2n}, Li.V{0n}}], Li.P{Li.C{9n}, Li.V{1n}}, Li.P{Li.C{7n}, Li.P{Li.V{0n}, Li.V{1n}}}, (hw, {==}))
      caps.step.loc(a, rest, fenv, kn, i, last, klast, loc, By.Know.at{w}, ek0, ea, {==}, {==}, ecost, ih1)
    case By.Know.list{+k1, +k2} Fa.Sym.list{+loc, +s1, +s2} _ ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.loc{loc} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.list{loc, s1, s2}, es0)
      caps.step.loc(a, rest, fenv, kn, i, last, klast, loc, By.Know.list{k1, k2}, ek0, ea, {==}, {==},
        K.le.refl(Nat.add(9n, By.Caps.cost(By.Atoms.know(rest, kn), 1n, 2n))), ih1)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}} _ ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{Fl.Val.lab{j}} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, Fl.Val.lab{j}, By.Know.lab{}, ek0, ea, Unit{}, {==}, {==}, {==}, ih0)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} _ ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, Fl.Val.nil{}, By.Know.nil{}, ek0, ea, Unit{}, {==}, {==}, {==}, ih0)
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}} _ ek0 es0:
      +ea : {Fa.Atom.flat(fenv, a) == Fl.Atom.imm{v} : Fl.Atom} =
        Equal.cong(Fa.Sym, Fl.Atom, z => Fa.Sym.at(z), Fa.Env.sym(fenv, a), Fa.Sym.atom{Fl.Atom.imm{v}}, es0)
      caps.step.imm(a, rest, fenv, kn, i, last, klast, v, By.Know.imm{}, ek0, ea, Unit{}, {==}, {==}, {==}, ih0)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.at{_} Fa.Sym.list{_, _, _} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.list{_, _} Fa.Sym.atom{_} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.lab{} Fa.Sym.list{_, _, _} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{_}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{_, _, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{_, _}}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.nil{} Fa.Sym.list{_, _, _} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)
    case By.Know.imm{} Fa.Sym.list{_, _, _} e _ _:
      Empty.absurd(CapsOk(Con{a, rest}, fenv, kn, i, last, klast), e)

def caps.ok(as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +he: EnvMatch(fenv, kn), +hl: Rel(klast, atoms.syms(last))) ->
  CapsOk(as, fenv, kn, i, last, klast):
  match as:
    case Nil{}:
      ({==}, (hl, ({==}, {==})))
    case Con{+a, +rest}:
      caps.step(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), a, rest, fenv, kn, i, last, klast, {==}, {==},
        env.sym.match(fenv, kn, a, he),
        caps.ok(rest, fenv, kn, i, last, klast, he, hl),
        caps.ok(rest, fenv, kn, 1n+i, last, klast, he, hl))

# LitCont & ListCont: Data continuations for Fa.Lit.code and Fa.Atoms.list
# ------------------------------------------------------------------------

type LitCont is Data:
  LitCont.ret{}
  LitCont.pair{q: Bk.Quan, x: Fl.Atom, next: LitCont}
  LitCont.right{q: Bk.Quan, b: Cd0.Val, next: LitCont}

def LitCont.app(k: LitCont, +a: Fl.Atom, +n: Nat) -> Fl.Code:
  match k:
    case LitCont.ret{}:
      Fl.Code.ret{a}
    case LitCont.pair{q, x, next}:
      Fl.Code.op{Fl.Op.tup{q, x, a}, LitCont.app(next, Fl.Atom.loc{n}, 1n+n)}
    case LitCont.right{q, b, next}:
      Fa.Lit.code(b, n, y => +n3 => Fl.Code.op{Fl.Op.tup{q, a, y}, LitCont.app(next, Fl.Atom.loc{n3}, 1n+n3)})

def lit.code.w.tup.up(+w: Nat, +la: Nat, +lb: Nat, +wgo: Nat, +wr: Nat,
  h: Le(w, Nat.add(Nat.mul(4n, la), Nat.add(Nat.add(Nat.mul(4n, lb), Nat.add(43n, wgo)), wr)))) ->
  Le(w, Nat.add(Nat.mul(4n, Nat.add(67n, Nat.add(la, lb))), Nat.add(wgo, wr))):
  Li.le([w, la, lb, wgo, wr], [Li.F{Li.V{0n}, Li.P{Li.M{4n, Li.V{1n}}, Li.P{Li.P{Li.M{4n, Li.V{2n}}, Li.P{Li.C{43n}, Li.V{3n}}}, Li.V{4n}}}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{67n}, Li.P{Li.V{1n}, Li.V{2n}}}}, Li.P{Li.V{3n}, Li.V{4n}}}, (h, {==}))

def lit.code.w.step(+q: Bk.Quan, +x: Fl.Atom, +y: Fl.Atom, +c0: Fl.Code, +se3: Sl.Env, +ke: Nt.Exp, +m3: Nat, +r: Cd.Out, +wgo: Nat,
  +hs3: {ExpsSimple(Env.es(se3)) == True{} : Bool},
  hnext: Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)), Nat.add(wgo, Out.w(r)))) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)), m3, r)), Nat.add(Nat.add(43n, wgo), Out.w(r))):
  +next = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)
  +es = {[Sl.Atom.exp(se3, x), Sl.Atom.exp(se3, y)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se3, x)), Simple(Sl.Atom.exp(se3, y)) && True{}, atom.simple(se3, x, hs3), K.and.i(Simple(Sl.Atom.exp(se3, y)), True{}, atom.simple(se3, y, hs3), {==}))
  %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)),
    Nt.Ins.cell{Nt.Cell.pair{q}, es, Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3))},
    gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3), Fl.Op.room(Fl.Op.tup{q, x, y}), d => Sl.Op.ins(Fl.Op.tup{q, x, y}, se3, m3, d))) :
    Le(Out.w(Cd.Ins.code(_, m3, r)), Nat.add(Nat.add(43n, wgo), Out.w(r)))
  Li.le([Out.w(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Out.w(next), wgo, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{32n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.P{Li.C{43n}, Li.V{2n}}, Li.V{3n}}, (cell.put.w(Nt.Cell.pair{q}, es, m3, next, hes), (hnext, {==})))

def lit.code.w.go(num: Maybe<&2, Fl.Val>, +q: Bk.Quan, +a: Cd0.Val, +b: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Out.w(r))),
  hnone: (@+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
      {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
      Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Out.w(r)))) ->
    Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r)),
      Nat.add(Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), Nat.add(wgo, Out.w(r))))) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.or(num, n, a0 => n0 => LitCont.app(k, a0, n0),
    go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), Nat.add(wgo, Out.w(r)))):
  match num:
    case Some{+val}:
      Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, Fl.Atom.imm{val}, n), senv, ke, m)), m, r)), Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), wgo, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.V{2n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}, (hgo(Fl.Atom.imm{val}, n, senv, m, hs), {==}))
    case None{}:
      hnone(hgo)

def lit.code.w(v: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, a, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Out.w(r)))) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a0 => n0 => LitCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(4n, By.Lit.cost(v, 1n, 2n)), Nat.add(wgo, Out.w(r)))):
  match v:
    case Cd0.Val.lab{+j}:
      hgo(Fl.Atom.imm{Fl.Val.lab{j}}, n, senv, m, hs)
    case Cd0.Val.tup{+q, +a, +b}:
      lit.code.w.go(Fc.Lit.number(Cd0.Val.tup{q, a, b}), q, a, b, n, senv, ke, m, r, wgo, hs, k, hgo,
        hgo2 =>
          lit.code.w.tup.up(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r)),
            By.Lit.cost(a, 1n, 2n), By.Lit.cost(b, 1n, 2n), wgo, Out.w(r),
            lit.code.w(a, n, senv, ke, m, r, Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(43n, wgo)), hs, LitCont.right{q, b, k},
              +x => +n2 => +se2 => +m2 => +hs2 =>
                (%Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(43n, wgo)), Out.w(r)),
                   Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(Nat.add(43n, wgo), Out.w(r))),
                   K.add.assoc(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(43n, wgo), Out.w(r))) :
                  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(b, n2, y => n3 => LitCont.app(LitCont.pair{q, x, k}, y, n3)), se2, ke, m2)), m2, r)), _);
                 lit.code.w(b, n2, se2, ke, m2, r, Nat.add(43n, wgo), hs2, LitCont.pair{q, x, k},
                   +y => +n3 => +se3 => +m3 => +hs3 =>
                     lit.code.w.step(q, x, y, LitCont.app(k, Fl.Atom.loc{n3}, 1n+n3), se3, ke, m3, r, wgo, hs3,
                       hgo2(Fl.Atom.loc{n3}, 1n+n3, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), 1n+m3, env.snoc.simple(se3, Nt.Exp.loc{m3}, hs3, {==}))))))))
    case Cd0.Val.rfl{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.opq{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.fun{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.exp{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.pap{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.nil{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.con{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)

def lit.code.top.step(+q: Bk.Quan, +x: Fl.Atom, +y: Fl.Atom, +c0: Fl.Code, +se3: Sl.Env, +ke: Nt.Exp, +m3: Nat, +r: Cd.Out, +cgo: Nat,
  +hs3: {ExpsSimple(Env.es(se3)) == True{} : Bool},
  hn: Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r))),
    Nat.max(Nat.add(Nat.mul(16n, 1n+m3), cgo), Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)), m3, r))),
    Nat.max(Nat.add(Nat.mul(16n, m3), Nat.add(103n, cgo)), Nat.mul(16n, Out.top(r)))):
  +next = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)
  +es = {[Sl.Atom.exp(se3, x), Sl.Atom.exp(se3, y)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se3, x)), Simple(Sl.Atom.exp(se3, y)) && True{}, atom.simple(se3, x, hs3), K.and.i(Simple(Sl.Atom.exp(se3, y)), True{}, atom.simple(se3, y, hs3), {==}))
  +M = Nat.max(Nat.add(Nat.mul(16n, m3), Nat.add(103n, cgo)), Nat.mul(16n, Out.top(r)))
  +hc : Le(Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(2n+m3, Out.top(next))) =
    K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(Nat.max(1n+m3, 2n+m3), Out.top(next)), Nat.max(2n+m3, Out.top(next)),
      cell.put.top(Nt.Cell.pair{q}, es, m3, next, hes),
      max.mono(Nat.max(1n+m3, 2n+m3), 2n+m3, Out.top(next), Out.top(next), As.max.le(1n+m3, 2n+m3, 2n+m3, K.le.succ(1n+m3, 1n+m3, K.le.refl(1n+m3)), K.le.refl(2n+m3)), K.le.refl(Out.top(next))))
  %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)),
    Nt.Ins.cell{Nt.Cell.pair{q}, es, Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3))},
    gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3), Fl.Op.room(Fl.Op.tup{q, x, y}), d => Sl.Op.ins(Fl.Op.tup{q, x, y}, se3, m3, d))) :
    Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m3, r))), M)
  K.le.trans(Nat.mul(16n, Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next))),
    Nat.mul(16n, Nat.max(2n+m3, Out.top(next))), M,
    Li.le([Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(2n+m3, Out.top(next))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (hc, {==})),
    mul16.max.le(2n+m3, Out.top(next), M,
      K.le.trans(Nat.mul(16n, 2n+m3), Nat.add(Nat.mul(16n, m3), Nat.add(103n, cgo)), M,
        Li.le([m3, cgo], Nil{}, Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.C{103n}, Li.V{1n}}}, {==}),
        As.max.l(Nat.add(Nat.mul(16n, m3), Nat.add(103n, cgo)), Nat.mul(16n, Out.top(r)))),
      K.le.trans(Nat.mul(16n, Out.top(next)), Nat.max(Nat.add(Nat.mul(16n, 1n+m3), cgo), Nat.mul(16n, Out.top(r))), M, hn,
        max.mono(Nat.add(Nat.mul(16n, 1n+m3), cgo), Nat.add(Nat.mul(16n, m3), Nat.add(103n, cgo)), Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          Li.le([m3, cgo], Nil{}, Li.P{Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.V{1n}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.C{103n}, Li.V{1n}}}, {==}),
          K.le.refl(Nat.mul(16n, Out.top(r)))))))

def lit.code.top.go(num: Maybe<&2, Fl.Val>, +q: Bk.Quan, +a: Cd0.Val, +b: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r))),
      Nat.max(Nat.add(Nat.mul(16n, m2), cgo), Nat.mul(16n, Out.top(r)))),
  hnone: (@+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
      {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
      Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r))),
        Nat.max(Nat.add(Nat.mul(16n, m2), cgo), Nat.mul(16n, Out.top(r))))) ->
    Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r))),
      Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.or(num, n, a0 => n0 => LitCont.app(k, a0, n0),
    go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(16n, Out.top(r)))):
  match num:
    case Some{+val}:
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, Fl.Atom.imm{val}, n), senv, ke, m)), m, r))),
        Nat.max(Nat.add(Nat.mul(16n, m), cgo), Nat.mul(16n, Out.top(r))),
        Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(16n, Out.top(r))),
        hgo(Fl.Atom.imm{val}, n, senv, m, hs),
        max.mono(Nat.add(Nat.mul(16n, m), cgo), Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)),
          Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          Li.le([m, By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo], Nil{}, Li.P{Li.M{16n, Li.V{0n}}, Li.V{2n}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}),
          K.le.refl(Nat.mul(16n, Out.top(r)))))
    case None{}:
      hnone(hgo)

def lit.code.top(v: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(LitCont.app(k, a, n2), se2, ke, m2)), m2, r))),
      Nat.max(Nat.add(Nat.mul(16n, m2), cgo), Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a0 => n0 => LitCont.app(k, a0, n0)), senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(v, 5n, 5n), cgo)), Nat.mul(16n, Out.top(r)))):
  match v:
    case Cd0.Val.lab{+j}:
      hgo(Fl.Atom.imm{Fl.Val.lab{j}}, n, senv, m, hs)
    case Cd0.Val.tup{+q, +a, +b}:
      lit.code.top.go(Fc.Lit.number(Cd0.Val.tup{q, a, b}), q, a, b, n, senv, ke, m, r, cgo, hs, k, hgo,
        hgo2 =>
          K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r))),
            Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(a, 5n, 5n), Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(103n, cgo)))), Nat.mul(16n, Out.top(r))),
            Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(16n, Out.top(r))),
            lit.code.top(a, n, senv, ke, m, r, Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(103n, cgo)), hs, LitCont.right{q, b, k},
              +x => +n2 => +se2 => +m2 => +hs2 =>
                lit.code.top(b, n2, se2, ke, m2, r, Nat.add(103n, cgo), hs2, LitCont.pair{q, x, k},
                  +y => +n3 => +se3 => +m3 => +hs3 =>
                    lit.code.top.step(q, x, y, LitCont.app(k, Fl.Atom.loc{n3}, 1n+n3), se3, ke, m3, r, cgo, hs3,
                      hgo2(Fl.Atom.loc{n3}, 1n+n3, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), 1n+m3, env.snoc.simple(se3, Nt.Exp.loc{m3}, hs3, {==}))))),
            max.mono(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(a, 5n, 5n), Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(103n, cgo)))),
              Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(103n, Nat.add(By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n))), cgo)),
              Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
              Li.le([m, By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n), cgo], Nil{}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.P{Li.C{103n}, Li.V{3n}}}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{103n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.V{3n}}}, {==}),
              K.le.refl(Nat.mul(16n, Out.top(r))))))
    case Cd0.Val.rfl{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.opq{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.fun{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.exp{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.pap{_, _, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.nil{}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)
    case Cd0.Val.con{_, _}:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n, senv, m, hs)

type ListCont is Data:
  ListCont.jump{f: Nt.Fn, pre: List<&2, Fl.Atom>}
  ListCont.con{a: Fl.Atom, next: ListCont}

def ListCont.app(k: ListCont, +p: Fl.Atom, +n: Nat) -> Fl.Code:
  match k:
    case ListCont.jump{f, pre}:
      Fl.Code.jump{f, List.append(&2, Fl.Atom, pre, [p])}
    case ListCont.con{a, next}:
      Fl.Code.op{Fl.Op.con{a, p}, ListCont.app(next, Fl.Atom.loc{n}, 1n+n)}

def atoms.list.w.step(+a: Fl.Atom, +p: Fl.Atom, +c0: Fl.Code, +se2: Sl.Env, +ke: Nt.Exp, +m2: Nat, +r: Cd.Out, +wgo: Nat,
  +hs2: {ExpsSimple(Env.es(se2)) == True{} : Bool},
  hnext: Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)), Nat.add(wgo, Out.w(r)))) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)), m2, r)), Nat.add(Nat.add(31n, wgo), Out.w(r))):
  +next = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)
  +es = {[Sl.Atom.exp(se2, a), Sl.Atom.exp(se2, p)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se2, a)), Simple(Sl.Atom.exp(se2, p)) && True{}, atom.simple(se2, a, hs2), K.and.i(Simple(Sl.Atom.exp(se2, p)), True{}, atom.simple(se2, p, hs2), {==}))
  %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)),
    Nt.Ins.call{Sl.Rt.cons(), es, Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2))},
    gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2), Fl.Op.room(Fl.Op.con{a, p}), d => Sl.Op.ins(Fl.Op.con{a, p}, se2, m2, d))) :
    Le(Out.w(Cd.Ins.code(_, m2, r)), Nat.add(Nat.add(31n, wgo), Out.w(r)))
  Li.le([Out.w(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next)), Out.w(next), wgo, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{22n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.P{Li.C{31n}, Li.V{2n}}, Li.V{3n}}, (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next, hes), (hnext, {==})))

def le.add.mul31(+w: Nat, +l: Nat, +wgo: Nat, +wr: Nat,
  h: Le(w, Nat.add(Nat.mul(31n, l), Nat.add(Nat.add(31n, wgo), wr)))) ->
  Le(w, Nat.add(Nat.mul(31n, 1n+l), Nat.add(wgo, wr))):
  Li.le([w, l, wgo, wr], [Li.F{Li.V{0n}, Li.P{Li.M{31n, Li.V{1n}}, Li.P{Li.P{Li.C{31n}, Li.V{2n}}, Li.V{3n}}}}], Li.V{0n}, Li.P{Li.M{31n, Li.P{Li.C{1n}, Li.V{1n}}}, Li.P{Li.V{2n}, Li.V{3n}}}, (h, {==}))

def atoms.list.w(as: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: ListCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(ListCont.app(k, a, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Out.w(r)))) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, a0 => n0 => ListCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(31n, List.length(&2, Fl.Atom, as)), Nat.add(wgo, Out.w(r)))):
  match as:
    case Nil{}:
      hgo(Fl.Atom.imm{Fl.Val.nil{}}, n, senv, m, hs)
    case Con{+a, +rest}:
      le.add.mul31(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(rest, n, p => n2 => ListCont.app(ListCont.con{a, k}, p, n2)), senv, ke, m)), m, r)),
        List.length(&2, Fl.Atom, rest), wgo, Out.w(r),
        atoms.list.w(rest, n, senv, ke, m, r, Nat.add(31n, wgo), hs, ListCont.con{a, k},
          +p => +n2 => +se2 => +m2 => +hs2 =>
            atoms.list.w.step(a, p, ListCont.app(k, Fl.Atom.loc{n2}, 1n+n2), se2, ke, m2, r, wgo, hs2,
              hgo(Fl.Atom.loc{n2}, 1n+n2, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), 1n+m2, env.snoc.simple(se2, Nt.Exp.loc{m2}, hs2, {==})))))

def atoms.list.top.step(+a: Fl.Atom, +p: Fl.Atom, +c0: Fl.Code, +se2: Sl.Env, +ke: Nt.Exp, +m2: Nat, +r: Cd.Out, +tgo: Nat,
  +hs2: {ExpsSimple(Env.es(se2)) == True{} : Bool},
  hnext: Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)),
    Nat.max(Nat.add(tgo, 1n+m2), Out.top(r)))) ->
  Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)), m2, r)),
    Nat.max(Nat.add(1n+Nat.max(2n, tgo), m2), Out.top(r))):
  +next = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)
  +es = {[Sl.Atom.exp(se2, a), Sl.Atom.exp(se2, p)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se2, a)), Simple(Sl.Atom.exp(se2, p)) && True{}, atom.simple(se2, a, hs2), K.and.i(Simple(Sl.Atom.exp(se2, p)), True{}, atom.simple(se2, p, hs2), {==}))
  +M = Nat.max(Nat.add(1n+Nat.max(2n, tgo), m2), Out.top(r))
  %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)),
    Nt.Ins.call{Sl.Rt.cons(), es, Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2))},
    gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2), Fl.Op.room(Fl.Op.con{a, p}), d => Sl.Op.ins(Fl.Op.con{a, p}, se2, m2, d))) :
    Le(Out.top(Cd.Ins.code(_, m2, r)), M)
  K.le.trans(Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next)),
    Nat.max(Nat.max(1n+m2, 1n+m2), Out.top(next)), M,
    call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next, hes),
    As.max.le(Nat.max(1n+m2, 1n+m2), Out.top(next), M,
      K.le.trans(Nat.max(1n+m2, 1n+m2), Nat.add(1n+Nat.max(2n, tgo), m2), M,
        As.max.le(1n+m2, 1n+m2, Nat.add(1n+Nat.max(2n, tgo), m2),
          Li.le([Nat.max(2n, tgo), m2], Nil{}, Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, {==}),
          Li.le([Nat.max(2n, tgo), m2], Nil{}, Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, {==})),
        As.max.l(Nat.add(1n+Nat.max(2n, tgo), m2), Out.top(r))),
      K.le.trans(Out.top(next), Nat.max(Nat.add(tgo, 1n+m2), Out.top(r)), M, hnext,
        max.mono(Nat.add(tgo, 1n+m2), Nat.add(1n+Nat.max(2n, tgo), m2), Out.top(r), Out.top(r),
          Li.le([tgo, Nat.max(2n, tgo), m2], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{2n}}}, Li.P{Li.P{Li.C{1n}, Li.V{1n}}, Li.V{2n}}, (As.max.r(2n, tgo), {==})),
          K.le.refl(Out.top(r))))))

def atoms.list.top(as: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +tgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: ListCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(ListCont.app(k, a, n2), se2, ke, m2)), m2, r)),
      Nat.max(Nat.add(tgo, m2), Out.top(r)))) ->
  Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, a0 => n0 => ListCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, as), Nat.max(2n, tgo)), m), Out.top(r))):
  match as:
    case Nil{}:
      K.le.trans(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(ListCont.app(k, Fl.Atom.imm{Fl.Val.nil{}}, n), senv, ke, m)), m, r)),
        Nat.max(Nat.add(tgo, m), Out.top(r)),
        Nat.max(Nat.add(Nat.max(2n, tgo), m), Out.top(r)),
        hgo(Fl.Atom.imm{Fl.Val.nil{}}, n, senv, m, hs),
        max.mono(Nat.add(tgo, m), Nat.add(Nat.max(2n, tgo), m), Out.top(r), Out.top(r),
          Li.le([tgo, Nat.max(2n, tgo), m], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{2n}}, (As.max.r(2n, tgo), {==})),
          K.le.refl(Out.top(r))))
    case Con{+a, +rest}:
      +hm : Le(Nat.max(2n, 1n+Nat.max(2n, tgo)), 1n+Nat.max(2n, tgo)) =
        As.max.le(2n, 1n+Nat.max(2n, tgo), 1n+Nat.max(2n, tgo),
          K.le.succ(2n, Nat.max(2n, tgo), As.max.l(2n, tgo)), K.le.refl(1n+Nat.max(2n, tgo)))
      K.le.trans(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(rest, n, p => n2 => ListCont.app(ListCont.con{a, k}, p, n2)), senv, ke, m)), m, r)),
        Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo))), m), Out.top(r)),
        Nat.max(Nat.add(Nat.add(1n+List.length(&2, Fl.Atom, rest), Nat.max(2n, tgo)), m), Out.top(r)),
        atoms.list.top(rest, n, senv, ke, m, r, 1n+Nat.max(2n, tgo), hs, ListCont.con{a, k},
          +p => +n2 => +se2 => +m2 => +hs2 =>
            atoms.list.top.step(a, p, ListCont.app(k, Fl.Atom.loc{n2}, 1n+n2), se2, ke, m2, r, tgo, hs2,
              hgo(Fl.Atom.loc{n2}, 1n+n2, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), 1n+m2, env.snoc.simple(se2, Nt.Exp.loc{m2}, hs2, {==})))),
        max.mono(Nat.add(Nat.add(List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo))), m),
          Nat.add(Nat.add(1n+List.length(&2, Fl.Atom, rest), Nat.max(2n, tgo)), m), Out.top(r), Out.top(r),
          Li.le([List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo)), Nat.max(2n, tgo), m], [Li.F{Li.V{1n}, Li.P{Li.C{1n}, Li.V{2n}}}], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{3n}}, Li.P{Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}}, Li.V{3n}}, (hm, {==})),
          K.le.refl(Out.top(r))))

def atoms.flat.len(+fenv: Fa.Env(), as: List<&2, Cd0.Atom>) ->
  {List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, as)) == List.length(&2, Cd0.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, rest)), List.length(&2, Cd0.Atom, rest), atoms.flat.len(fenv, rest))

def atoms.fit.len.step(ok: Bool, m: Maybe<&2, List<&2, Fl.Atom>>, +dr: List<&2, Bool>, +ar: List<&2, Fl.Atom>, +x: Fl.Atom, +xs: List<&2, Fl.Atom>,
  em: {Fa.Atoms.fit(dr, ar) == m : Maybe<&2, List<&2, Fl.Atom>>},
  e: {Fa.Atoms.fit.con(ok, x, m) == Some{xs} : Maybe<&2, List<&2, Fl.Atom>>},
  ih: @+ys: List<&2, Fl.Atom> -> {Fa.Atoms.fit(dr, ar) == Some{ys} : Maybe<&2, List<&2, Fl.Atom>>} -> Le(List.length(&2, Fl.Atom, ys), List.length(&2, Fl.Atom, ar))) ->
  Le(List.length(&2, Fl.Atom, xs), 2n+List.length(&2, Fl.Atom, ar)):
  match ok m e em:
    case True{} Some{+ys} e0 em0:
      +eq = Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, List<&2, Fl.Atom>, z => Maybe.default(&2, List<&2, Fl.Atom>, z, Nil{}), Some{Con{x, ys}}, Some{xs}, e0)
      %eq : Le(List.length(&2, Fl.Atom, _), 2n+List.length(&2, Fl.Atom, ar))
      K.le.succ(List.length(&2, Fl.Atom, ys), List.length(&2, Fl.Atom, ar), ih(ys, em0))
    case False{} _ e0 _:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 2n+List.length(&2, Fl.Atom, ar)),
        Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, z => Maybe.is_some(&2, List<&2, Fl.Atom>, z), None{}, Some{xs}, e0))
    case True{} None{} e0 _:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 2n+List.length(&2, Fl.Atom, ar)),
        Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, z => Maybe.is_some(&2, List<&2, Fl.Atom>, z), None{}, Some{xs}, e0))

def atoms.fit.len(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, +xs: List<&2, Fl.Atom>,
  h: {Fa.Atoms.fit(ds, as) == Some{xs} : Maybe<&2, List<&2, Fl.Atom>>}) ->
  Le(List.length(&2, Fl.Atom, xs), List.length(&2, Fl.Atom, as)):
  match ds as h:
    case Nil{} Nil{} e:
      %Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, List<&2, Fl.Atom>, m => Maybe.default(&2, List<&2, Fl.Atom>, m, Nil{}), Some{Nil{}}, Some{xs}, e) : Le(List.length(&2, Fl.Atom, _), 0n)
      {==}
    case Con{+d, +dr} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+x, +ar}} e:
      atoms.fit.len.step(Sd.Name.is_eq(q, Cd0.Name.quan(d)), Fa.Atoms.fit(dr, ar), dr, ar, x, xs, {==}, e, +ys => em => atoms.fit.len(dr, ar, ys, em))
    case Nil{} Con{_, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Nil{} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 0n), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.loc{_}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.rfl{}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.opq{}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nil{}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.odd{_}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nat{_}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.u32{_}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, +ar} e:
      K.ff(Le(List.length(&2, Fl.Atom, xs), 1n+List.length(&2, Fl.Atom, ar)), Equal.cong(Maybe<&2, List<&2, Fl.Atom>>, Bool, m => Maybe.is_some(&2, List<&2, Fl.Atom>, m), None{}, Some{xs}, e))

def mul.succ(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(b, Nat.mul(p, 1n+b)), 1n+Nat.add(b, Nat.add(p, Nat.mul(p, b))), 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        Equal.cong(Nat, Nat, z => 1n+Nat.add(b, z), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ(p, b)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), K.add.assoc(b, p, Nat.mul(p, b))),
            Equal.trans(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(p, b)), Nat.add(b, p), Nat.add(p, b), K.add.comm(b, p)),
              K.add.assoc(p, b, Nat.mul(p, b))))))

def args.cost.ge(as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +r: Nat, +hr: Le(1n, r), +he: EnvMatch(fenv, kn)) ->
  Le(Nat.mul(Nat.add(9n, Nat.mul(3n, r)), List.length(&2, Cd0.Atom, as)), By.Args.cost(as, kn, r)):
  match as:
    case Nil{}:
      %Equal.sym(Nat, Nat.mul(Nat.add(9n, Nat.mul(3n, r)), 0n), 0n, mul.zero(Nat.add(9n, Nat.mul(3n, r)))) : Le(_, 0n)
      {==}
    case Con{+a, +rest}:
      +hp = atom.price.ge2(fenv, kn, a, r, hr, he)
      +ih = args.cost.ge(rest, fenv, kn, r, hr, he)
      %Equal.sym(Nat, Nat.mul(Nat.add(9n, Nat.mul(3n, r)), 1n+List.length(&2, Cd0.Atom, rest)),
        Nat.add(Nat.add(9n, Nat.mul(3n, r)), Nat.mul(Nat.add(9n, Nat.mul(3n, r)), List.length(&2, Cd0.Atom, rest))),
        mul.succ(Nat.add(9n, Nat.mul(3n, r)), List.length(&2, Cd0.Atom, rest))) : Le(_, By.Args.cost(Con{a, rest}, kn, r))
      Li.le([Nat.mul(Nat.add(9n, Nat.mul(3n, r)), List.length(&2, Cd0.Atom, rest)), By.Args.cost(rest, kn, r), r, By.Atom.price(a, kn, r)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.C{2n}, Li.V{3n}}], Li.P{Li.P{Li.C{9n}, Li.M{3n, Li.V{2n}}}, Li.V{0n}}, Li.P{Li.P{Li.C{7n}, Li.M{3n, Li.V{2n}}}, Li.P{Li.V{3n}, Li.V{1n}}}, (ih, (hp, {==})))

def lets.cost.r1(n: Nat) -> Le(Nat.mul(36n, n), Nat.mul(4n, By.Lets.cost(n, 1n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.le([p, By.Lets.cost(p, 1n)], [Li.F{Li.M{36n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}], Li.M{36n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.M{4n, Li.P{Li.C{55n}, Li.V{1n}}}, (lets.cost.r1(p), {==}))

def lets.cost.r5(n: Nat) -> Le(Nat.mul(16n, n), By.Lets.cost(n, 5n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.le([p, By.Lets.cost(p, 5n)], [Li.F{Li.M{16n, Li.V{0n}}, Li.V{1n}}], Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.C{79n}, Li.V{1n}}, (lets.cost.r5(p), {==}))

def tree.w.le(t: Sl.Tree) -> Le(Nat.mul(2n, Tree.w(t)), By.Tree.cost(t)):
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

def tree.or.cost(t: Sl.Tree, +u: Sl.Tree, hu: Le(1000n, By.Tree.cost(u))) -> Le(1000n, By.Tree.cost(Sl.Tree.or(t, u))):
  match t:
    case Sl.Tree.none{}:
      hu
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

def Tree.is_leaf(t: Sl.Tree) -> Bool:
  match t:
    case Sl.Tree.leaf{}:
      True{}
    case _:
      False{}

def Tree.is_node(t: Sl.Tree) -> Bool:
  match t:
    case Sl.Tree.node{}:
      True{}
    case _:
      False{}

def tree.of.leaf.go(b: Bool, +j: List<&2, Word(8n)>, eb: {Nm.Name.same(j, Sl.Name.leaf()) == b : Bool}, h: {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.leaf{} : Sl.Tree}) ->
  Le(1000n, By.Tree.cost(Sl.Tree.named(j))):
  match b eb h:
    case True{} eb0 _:
      %Equal.sym(Bool, Nm.Name.same(j, Sl.Name.leaf()), True{}, eb0) : Le(1000n, By.Tree.cost(Sl.Tree.or(Sl.Tree.if(_, Sl.Tree.leaf{}), Sl.Tree.if(Nm.Name.same(j, Sl.Name.node()), Sl.Tree.node{}))))
      {==}
    case False{} _ h0:
      K.ff(Le(1000n, By.Tree.cost(Sl.Tree.named(j))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.leaf.two(b: Bool, +j: List<&2, Word(8n)>, h: {Sl.Tree.if(b, Sl.Tree.node{}) == Sl.Tree.leaf{} : Sl.Tree}) ->
  K.P2({2n == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))):
  match b h:
    case True{} h0:
      K.ff(K.P2({2n == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.node{}, Sl.Tree.leaf{}, h0))
    case False{} h0:
      K.ff(K.P2({2n == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.leaf(+j: List<&2, Word(8n)>, r: Nat, h: {Sl.Tree.of(j, r) == Sl.Tree.leaf{} : Sl.Tree}) ->
  K.P2({r == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))):
  match r h:
    case 1n h0:
      ({==}, tree.of.leaf.go(Nm.Name.same(j, Sl.Name.leaf()), j, {==}, h0))
    case 0n h0:
      K.ff(K.P2({0n == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))),
        Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))
    case 2n h0:
      tree.of.leaf.two(Nm.Name.same(j, Sl.Name.node()), j, h0)
    case 3n+(+p) h0:
      K.ff(K.P2({3n+p == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))),
        Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.node.go(b: Bool, +j: List<&2, Word(8n)>, eb: {Nm.Name.same(j, Sl.Name.node()) == b : Bool}, h: {Sl.Tree.if(b, Sl.Tree.node{}) == Sl.Tree.node{} : Sl.Tree}) ->
  Le(1000n, By.Tree.cost(Sl.Tree.named(j))):
  match b eb h:
    case True{} eb0 _:
      %Equal.sym(Bool, Nm.Name.same(j, Sl.Name.node()), True{}, eb0) : Le(1000n, By.Tree.cost(Sl.Tree.or(Sl.Tree.if(Nm.Name.same(j, Sl.Name.leaf()), Sl.Tree.leaf{}), Sl.Tree.if(_, Sl.Tree.node{}))))
      tree.or.cost(Sl.Tree.if(Nm.Name.same(j, Sl.Name.leaf()), Sl.Tree.leaf{}), Sl.Tree.node{}, {==})
    case False{} _ h0:
      K.ff(Le(1000n, By.Tree.cost(Sl.Tree.named(j))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

def tree.of.node.one(b: Bool, +j: List<&2, Word(8n)>, h: {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.node{} : Sl.Tree}) ->
  K.P2({1n == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))):
  match b h:
    case True{} h0:
      K.ff(K.P2({1n == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.leaf{}, Sl.Tree.node{}, h0))
    case False{} h0:
      K.ff(K.P2({1n == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

def tree.of.node(+j: List<&2, Word(8n)>, r: Nat, h: {Sl.Tree.of(j, r) == Sl.Tree.node{} : Sl.Tree}) ->
  K.P2({r == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))):
  match r h:
    case 2n h0:
      ({==}, tree.of.node.go(Nm.Name.same(j, Sl.Name.node()), j, {==}, h0))
    case 0n h0:
      K.ff(K.P2({0n == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))
    case 1n h0:
      tree.of.node.one(Nm.Name.same(j, Sl.Name.leaf()), j, h0)
    case 3n+(+p) h0:
      K.ff(K.P2({3n+p == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

# code.self_top: local-count bound for Flat.c(Code.flat(c, ...))
# --------------------------------------------------------------

def SelfTopBound(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat) -> Data:
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r))))

def self.top.up(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +c1: Nat, +c2: Nat,
  h: SelfTopBound(fc, senv, ke, m, r, c1), hle: Le(c1, c2)) ->
  SelfTopBound(fc, senv, ke, m, r, c2):
  K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(c1, 64n)), Nat.mul(16n, Out.top(r))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(c2, 64n)), Nat.mul(16n, Out.top(r))),
    h,
    max.mono(Nat.add(Nat.mul(16n, m), Nat.add(c1, 64n)), Nat.add(Nat.mul(16n, m), Nat.add(c2, 64n)),
      Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
      Li.le([m, c1, c2], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{64n}}}, (hle, {==})),
      K.le.refl(Nat.mul(16n, Out.top(r)))))

def self.top.stuck(+senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat) ->
  SelfTopBound(Fl.Code.stuck{}, senv, ke, m, r, cost):
  %Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Out.top(r), ins.stuck.top(m, r)) :
    Le(Nat.mul(16n, _), Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r))))
  As.max.r(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))

def self.top.leaf(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +d: Nat, +cost: Nat,
  ho: Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Out.top(r))),
  hd: Le(Nat.mul(16n, d), Nat.add(cost, 64n))) ->
  SelfTopBound(fc, senv, ke, m, r, cost):
  +M = Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))
  K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.mul(16n, Nat.max(Nat.add(d, m), Out.top(r))), M,
    Li.le([Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Out.top(r))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (ho, {==})),
    mul16.max.le(Nat.add(d, m), Out.top(r), M,
      K.le.trans(Nat.mul(16n, Nat.add(d, m)), Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), M,
        Li.le([d, m, cost], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{64n}}}], Li.M{16n, Li.P{Li.V{0n}, Li.V{1n}}}, Li.P{Li.M{16n, Li.V{1n}}, Li.P{Li.V{2n}, Li.C{64n}}}, (hd, {==})),
        As.max.l(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))),
      As.max.r(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))))

def self.top.step(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +d: Nat, +dm: Nat, +sub_top: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), sub_top)),
  h2: Le(Nat.mul(16n, sub_top), Nat.max(Nat.add(Nat.mul(16n, Nat.add(dm, m)), Nat.add(csub, 64n)), Nat.mul(16n, Out.top(r)))),
  hd: Le(Nat.mul(16n, d), Nat.add(cost, 64n)),
  hdm: Le(Nat.add(Nat.mul(16n, dm), csub), cost)) ->
  SelfTopBound(fc, senv, ke, m, r, cost):
  +M = Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))
  K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.mul(16n, Nat.max(Nat.add(d, m), sub_top)), M,
    Li.le([Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), sub_top)], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (h1, {==})),
    mul16.max.le(Nat.add(d, m), sub_top, M,
      K.le.trans(Nat.mul(16n, Nat.add(d, m)), Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), M,
        Li.le([d, m, cost], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{64n}}}], Li.M{16n, Li.P{Li.V{0n}, Li.V{1n}}}, Li.P{Li.M{16n, Li.V{1n}}, Li.P{Li.V{2n}, Li.C{64n}}}, (hd, {==})),
        As.max.l(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r)))),
      K.le.trans(Nat.mul(16n, sub_top), Nat.max(Nat.add(Nat.mul(16n, Nat.add(dm, m)), Nat.add(csub, 64n)), Nat.mul(16n, Out.top(r))), M, h2,
        max.mono(Nat.add(Nat.mul(16n, Nat.add(dm, m)), Nat.add(csub, 64n)), Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)),
          Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          Li.le([dm, m, csub, cost], [Li.F{Li.P{Li.M{16n, Li.V{0n}}, Li.V{2n}}, Li.V{3n}}], Li.P{Li.M{16n, Li.P{Li.V{0n}, Li.V{1n}}}, Li.P{Li.V{2n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{1n}}, Li.P{Li.V{3n}, Li.C{64n}}}, (hdm, {==})),
          K.le.refl(Nat.mul(16n, Out.top(r)))))))

def code.with.top(fc: Fl.Code, f: Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+c0: Fl.Code -> {fc == c0 : Fl.Code} -> SelfTopBound(f(c0), senv, ke, m, r, cost)) ->
  SelfTopBound(Fa.Code.with(fc, f), senv, ke, m, r, cost):
  match fc hgo:
    case Fl.Code.stuck{} _:
      self.top.stuck(senv, ke, m, r, cost)
    case Fl.Code.op{a, b} g:
      g(Fl.Code.op{a, b}, {==})
    case Fl.Code.push{a, b, c} g:
      g(Fl.Code.push{a, b, c}, {==})
    case Fl.Code.open{a, b} g:
      g(Fl.Code.open{a, b}, {==})
    case Fl.Code.more{a, b, c} g:
      g(Fl.Code.more{a, b, c}, {==})
    case Fl.Code.split{a, b, c} g:
      g(Fl.Code.split{a, b, c}, {==})
    case Fl.Code.unpair{a, b} g:
      g(Fl.Code.unpair{a, b}, {==})
    case Fl.Code.pair{a, b, c} g:
      g(Fl.Code.pair{a, b, c}, {==})
    case Fl.Code.data{a, b} g:
      g(Fl.Code.data{a, b}, {==})
    case Fl.Code.rfl{a, b} g:
      g(Fl.Code.rfl{a, b}, {==})
    case Fl.Code.mat{a, b, c, d} g:
      g(Fl.Code.mat{a, b, c, d}, {==})
    case Fl.Code.norm{a, b} g:
      g(Fl.Code.norm{a, b}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} g:
      g(Fl.Code.arm{a, b, c, d, e, h}, {==})
    case Fl.Code.num{a, b, c, d} g:
      g(Fl.Code.num{a, b, c, d}, {==})
    case Fl.Code.test{a, b, c, d, e} g:
      g(Fl.Code.test{a, b, c, d, e}, {==})
    case Fl.Code.len{a, b, c} g:
      g(Fl.Code.len{a, b, c}, {==})
    case Fl.Code.at{a, b, c, d, e} g:
      g(Fl.Code.at{a, b, c, d, e}, {==})
    case Fl.Code.put{a, b, c, d, e, h} g:
      g(Fl.Code.put{a, b, c, d, e, h}, {==})
    case Fl.Code.ret{a} g:
      g(Fl.Code.ret{a}, {==})
    case Fl.Code.eval{a} g:
      g(Fl.Code.eval{a}, {==})
    case Fl.Code.app{a, b, c} g:
      g(Fl.Code.app{a, b, c}, {==})
    case Fl.Code.apply{a, b, c} g:
      g(Fl.Code.apply{a, b, c}, {==})
    case Fl.Code.jump{a, b} g:
      g(Fl.Code.jump{a, b}, {==})
    case Fl.Code.min{a, b} g:
      g(Fl.Code.min{a, b}, {==})

def flat.with.top(rf: Fa.Flat, f: Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+c0: Fl.Code -> {Flat.c(rf) == c0 : Fl.Code} -> SelfTopBound(f(c0), senv, ke, m, r, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.with(rf, f)), senv, ke, m, r, cost):
  match rf hgo:
    case Fa.Flat{fc, _, _} g:
      code.with.top(fc, f, senv, ke, m, r, cost, g)

def code.or.top.stuck(c2: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+a: Fl.Code -> @+b: Fl.Code -> {Fl.Code.stuck{} == a : Fl.Code} -> {c2 == b : Fl.Code} -> SelfTopBound(f(a, b), senv, ke, m, r, cost)) ->
  SelfTopBound(Fa.Code.or(Fl.Code.stuck{}, c2, f), senv, ke, m, r, cost):
  match c2 hgo:
    case Fl.Code.stuck{} _:
      self.top.stuck(senv, ke, m, r, cost)
    case Fl.Code.op{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.op{a, b}, {==}, {==})
    case Fl.Code.push{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.push{a, b, c}, {==}, {==})
    case Fl.Code.open{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.open{a, b}, {==}, {==})
    case Fl.Code.more{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.more{a, b, c}, {==}, {==})
    case Fl.Code.split{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.split{a, b, c}, {==}, {==})
    case Fl.Code.unpair{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.unpair{a, b}, {==}, {==})
    case Fl.Code.pair{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.pair{a, b, c}, {==}, {==})
    case Fl.Code.data{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.data{a, b}, {==}, {==})
    case Fl.Code.rfl{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.rfl{a, b}, {==}, {==})
    case Fl.Code.mat{a, b, c, d} g:
      g(Fl.Code.stuck{}, Fl.Code.mat{a, b, c, d}, {==}, {==})
    case Fl.Code.norm{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.norm{a, b}, {==}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} g:
      g(Fl.Code.stuck{}, Fl.Code.arm{a, b, c, d, e, h}, {==}, {==})
    case Fl.Code.num{a, b, c, d} g:
      g(Fl.Code.stuck{}, Fl.Code.num{a, b, c, d}, {==}, {==})
    case Fl.Code.test{a, b, c, d, e} g:
      g(Fl.Code.stuck{}, Fl.Code.test{a, b, c, d, e}, {==}, {==})
    case Fl.Code.len{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.len{a, b, c}, {==}, {==})
    case Fl.Code.at{a, b, c, d, e} g:
      g(Fl.Code.stuck{}, Fl.Code.at{a, b, c, d, e}, {==}, {==})
    case Fl.Code.put{a, b, c, d, e, h} g:
      g(Fl.Code.stuck{}, Fl.Code.put{a, b, c, d, e, h}, {==}, {==})
    case Fl.Code.ret{a} g:
      g(Fl.Code.stuck{}, Fl.Code.ret{a}, {==}, {==})
    case Fl.Code.eval{a} g:
      g(Fl.Code.stuck{}, Fl.Code.eval{a}, {==}, {==})
    case Fl.Code.app{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.app{a, b, c}, {==}, {==})
    case Fl.Code.apply{a, b, c} g:
      g(Fl.Code.stuck{}, Fl.Code.apply{a, b, c}, {==}, {==})
    case Fl.Code.jump{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.jump{a, b}, {==}, {==})
    case Fl.Code.min{a, b} g:
      g(Fl.Code.stuck{}, Fl.Code.min{a, b}, {==}, {==})

def code.or.top(c1: Fl.Code, +c2: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+a: Fl.Code -> @+b: Fl.Code -> {c1 == a : Fl.Code} -> {c2 == b : Fl.Code} -> SelfTopBound(f(a, b), senv, ke, m, r, cost)) ->
  SelfTopBound(Fa.Code.or(c1, c2, f), senv, ke, m, r, cost):
  match c1 hgo:
    case Fl.Code.stuck{} g:
      code.or.top.stuck(c2, f, senv, ke, m, r, cost, g)
    case Fl.Code.op{a, b} g:
      g(Fl.Code.op{a, b}, c2, {==}, {==})
    case Fl.Code.push{a, b, c} g:
      g(Fl.Code.push{a, b, c}, c2, {==}, {==})
    case Fl.Code.open{a, b} g:
      g(Fl.Code.open{a, b}, c2, {==}, {==})
    case Fl.Code.more{a, b, c} g:
      g(Fl.Code.more{a, b, c}, c2, {==}, {==})
    case Fl.Code.split{a, b, c} g:
      g(Fl.Code.split{a, b, c}, c2, {==}, {==})
    case Fl.Code.unpair{a, b} g:
      g(Fl.Code.unpair{a, b}, c2, {==}, {==})
    case Fl.Code.pair{a, b, c} g:
      g(Fl.Code.pair{a, b, c}, c2, {==}, {==})
    case Fl.Code.data{a, b} g:
      g(Fl.Code.data{a, b}, c2, {==}, {==})
    case Fl.Code.rfl{a, b} g:
      g(Fl.Code.rfl{a, b}, c2, {==}, {==})
    case Fl.Code.mat{a, b, c, d} g:
      g(Fl.Code.mat{a, b, c, d}, c2, {==}, {==})
    case Fl.Code.norm{a, b} g:
      g(Fl.Code.norm{a, b}, c2, {==}, {==})
    case Fl.Code.arm{a, b, c, d, e, h} g:
      g(Fl.Code.arm{a, b, c, d, e, h}, c2, {==}, {==})
    case Fl.Code.num{a, b, c, d} g:
      g(Fl.Code.num{a, b, c, d}, c2, {==}, {==})
    case Fl.Code.test{a, b, c, d, e} g:
      g(Fl.Code.test{a, b, c, d, e}, c2, {==}, {==})
    case Fl.Code.len{a, b, c} g:
      g(Fl.Code.len{a, b, c}, c2, {==}, {==})
    case Fl.Code.at{a, b, c, d, e} g:
      g(Fl.Code.at{a, b, c, d, e}, c2, {==}, {==})
    case Fl.Code.put{a, b, c, d, e, h} g:
      g(Fl.Code.put{a, b, c, d, e, h}, c2, {==}, {==})
    case Fl.Code.ret{a} g:
      g(Fl.Code.ret{a}, c2, {==}, {==})
    case Fl.Code.eval{a} g:
      g(Fl.Code.eval{a}, c2, {==}, {==})
    case Fl.Code.app{a, b, c} g:
      g(Fl.Code.app{a, b, c}, c2, {==}, {==})
    case Fl.Code.apply{a, b, c} g:
      g(Fl.Code.apply{a, b, c}, c2, {==}, {==})
    case Fl.Code.jump{a, b} g:
      g(Fl.Code.jump{a, b}, c2, {==}, {==})
    case Fl.Code.min{a, b} g:
      g(Fl.Code.min{a, b}, c2, {==}, {==})

def flat.or.top.of(r2: Fa.Flat, +c1: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+a: Fl.Code -> @+b: Fl.Code -> {c1 == a : Fl.Code} -> {Flat.c(r2) == b : Fl.Code} -> SelfTopBound(f(a, b), senv, ke, m, r, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.or.of(r2, c1, f)), senv, ke, m, r, cost):
  match r2 hgo:
    case Fa.Flat{c2, _, _} g:
      code.or.top(c1, c2, f, senv, ke, m, r, cost, g)

def flat.or.top(r1: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hgo: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+a: Fl.Code -> @+b: Fl.Code ->
    {Flat.c(r1) == a : Fl.Code} -> {Flat.c(next(bs2, u2)) == b : Fl.Code} -> SelfTopBound(f(a, b), senv, ke, m, r, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.or(r1, next, f)), senv, ke, m, r, cost):
  match r1 hgo:
    case Fa.Flat{+c1, +bs2, +u2} g:
      flat.or.top.of(next(bs2, u2), c1, f, senv, ke, m, r, cost, +a => +b => ea => eb => g(bs2, u2, a, b, ea, eb))

def self.top.call(mx: Maybe<&2, List<&2, Fl.Atom>>, +k: List<&2, Word(8n)>, +xs: List<&2, Fl.Atom>, +n: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  hc: Le(Nat.mul(16n, List.length(&2, Fl.Atom, xs)), cost)) ->
  SelfTopBound(Fa.Call.code(mx, k, xs, n), senv, ke, m, r, cost):
  match mx:
    case Some{+xs0}:
      +es = Sl.Atom.exps.then(senv, xs0, [ke])
      +hes = exps.simple.app(Sl.Atom.exps(senv, xs0), [ke], atoms.simple(senv, xs0, hs), K.and.i(Simple(ke), True{}, hke, {==}))
      self.top.leaf(Fl.Code.jump{Nt.Fn.call(k), xs0}, senv, ke, m, r, 2n, cost,
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, m, r, hes),
        Li.le([cost], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case None{}:
      +ht = atoms.list.top(xs, n, senv, ke, m, r, 2n, hs, ListCont.jump{Nt.Fn.tree(k), Nil{}},
        +p => _ => +se2 => +m2 => +hs2 =>
          +es = {[Sl.Atom.exp(se2, p), ke] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))
          jump.put.top(es, Cd.Word32.fn{Nt.Fn.tree(k)}, 0n, m2, r, hes))
      self.top.leaf(Fa.Atoms.list(xs, n, p => _ => Fl.Code.jump{Nt.Fn.tree(k), [p]}), senv, ke, m, r, Nat.add(List.length(&2, Fl.Atom, xs), 2n), cost, ht,
        Li.le([List.length(&2, Fl.Atom, xs), cost], [Li.F{Li.M{16n, Li.V{0n}}, Li.V{1n}}], Li.M{16n, Li.P{Li.V{0n}, Li.C{2n}}}, Li.P{Li.V{1n}, Li.C{64n}}, (hc, {==})))

def caps.count.le(xs: List<&2, By.Know>) -> Le(By.Caps.count(xs), List.length(&2, By.Know, xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{By.Know.at{_}, +rest}:
      caps.count.le(rest)
    case Con{By.Know.list{_, _}, +rest}:
      caps.count.le(rest)
    case Con{By.Know.lab{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))
    case Con{By.Know.nil{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))
    case Con{By.Know.imm{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le(rest))

def atoms.know.len(as: List<&2, Cd0.Atom>, +kn: List<&2, By.Know>) ->
  {List.length(&2, By.Know, By.Atoms.know(as, kn)) == List.length(&2, Cd0.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, By.Know, By.Atoms.know(rest, kn)), List.length(&2, Cd0.Atom, rest), atoms.know.len(rest, kn))

def self.top.push.blk(rb: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +nf: Nat, +cas: List<&2, Fl.Atom>, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2)), senv, Nt.Exp.loc{m}, 1n+m, r, csub),
  hc: Le(Nat.add(16n, csub), cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.block(rb, o, w, nf, f => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), c => Fl.Code.push{f, cas, c}))), senv, ke, m, r, cost):
  match rb:
    case Fa.Flat{bc, bs0, +u0}:
      +fn = Fa.Place.fn(o, u0)
      +bs2 = {Con{Fl.Block{fn, w, nf, bc}, bs0} : List<&2, Fl.Block>}
      flat.with.top(rest(bs2, 1n+u0), c => Fl.Code.push{fn, cas, c}, senv, ke, m, r, cost,
        +c0 => ec0 =>
          +mm = Nat.add(2n, List.length(&2, Fl.Atom, cas))
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{mm, fn}}, Con{ke, Sl.Atom.exps(senv, cas)}}
          +hes = K.and.i(True{}, Simple(ke) && ExpsSimple(Sl.Atom.exps(senv, cas)), {==},
            K.and.i(Simple(ke), ExpsSimple(Sl.Atom.exps(senv, cas)), hke, atoms.simple(senv, cas, hs)))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m)), 1n+m, r)
          +hsub : SelfTopBound(c0, senv, Nt.Exp.loc{m}, 1n+m, r, csub) =
            (%ec0 : SelfTopBound(_, senv, Nt.Exp.loc{m}, 1n+m, r, csub); hrest(bs2, 1n+u0))
          +hcel : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), m, r)), Nat.max(3n+m, Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.frame{}, es, Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m), mm, c => Nt.Ins.cell{Nt.Cell.frame{}, es, c})) :
              Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(3n+m, Out.top(sub)));
             +hlen : Le(Nat.add(List.length(&2, Nt.Exp, es), m), 3n+m) =
               (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), List.length(&2, Fl.Atom, cas), atom.exps.len(senv, cas)) :
                 Le(Nat.add(2n+_, m), 3n+m);
                Li.le([List.length(&2, Fl.Atom, cas), m], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.V{1n}}, Li.P{Li.C{3n}, Li.V{1n}}, (hle1, {==})))
             K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)),
               Nat.max(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), Out.top(sub)),
               Nat.max(3n+m, Out.top(sub)), cell.put.top(Nt.Cell.frame{}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), 3n+m, Out.top(sub), Out.top(sub),
                 As.max.le(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m), 3n+m,
                   Li.le([m], Nil{}, Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{3n}, Li.V{0n}}, {==}), hlen),
                 K.le.refl(Out.top(sub)))))
          self.top.step(Fl.Code.push{fn, cas, c0}, senv, ke, m, r, 3n, 1n, Out.top(sub), csub, cost,
            hcel, hsub,
            Li.le([cost], Nil{}, Li.C{48n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}), hc))

def self.top.push(cp: Fa.Caps, +o: Fa.Place, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2)), senv, Nt.Exp.loc{m}, 1n+m, r, csub),
  hc: Le(Nat.add(16n, csub), cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.push(cp, o, body, rest)), senv, ke, m, r, cost):
  match cp hle1:
    case Fa.Caps{+cas, +cenv} h1:
      self.top.push.blk(body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, cas), cas, rest, senv, ke, m, r, csub, cost, hs, hke, h1, hrest, hc)

def self.top.hold(cas: List<&2, Fl.Atom>, +fv: Fl.Val, +op: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cnt: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hcell: @+a: Fl.Atom -> @+as: List<&2, Fl.Atom> -> @+csub: Fl.Code -> @+ecas: {cas == Con{a, as} : List<&2, Fl.Atom>} ->
    Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{op, csub}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)))),
  hrest0: SelfTopBound(Flat.c(rest(Fl.Atom.imm{fv}, n)), senv, ke, m, r, c0),
  hrest1: SelfTopBound(Flat.c(rest(Fl.Atom.loc{n}, 1n+n)), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1),
  hc0: Le(c0, cost0),
  hc1: Le(Nat.add(16n, c1), cost1)) ->
  SelfTopBound(Flat.c(Fa.Flat.hold(cas, fv, op, n, rest)), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cas ecnt hcell:
    case Nil{} e0 _:
      %e0 : SelfTopBound(Flat.c(rest(Fl.Atom.imm{fv}, n)), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      self.top.up(Flat.c(rest(Fl.Atom.imm{fv}, n)), senv, ke, m, r, c0, cost0, hrest0, hc0)
    case Con{+a, +as} e0 hcl:
      %e0 : SelfTopBound(Flat.c(Fa.Flat.with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{op, c})), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      flat.with.top(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{op, c}, senv, ke, m, r, cost1,
        +csub => ecsub =>
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)
          +hsub : SelfTopBound(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1) =
            (%ecsub : SelfTopBound(_, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1); hrest1)
          self.top.step(Fl.Code.op{op, csub}, senv, ke, m, r, 2n, 1n, Out.top(sub), c1, cost1,
            hcl(a, as, csub, {==}), hsub,
            Li.le([cost1], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}), hc1))

def self.top.clo.blk(rb: Fa.Flat, +o: Fa.Place, +d: Bool, +nf: Nat, +cas: List<&2, Fl.Atom>, +n: Nat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cnt: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hrest0: @+f: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{f, Fl.Val.nil{}}}, n)), senv, ke, m, r, c0),
  hrest1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n)), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1),
  hc0: Le(c0, cost0),
  hc1: Le(Nat.add(16n, c1), cost1)) ->
  SelfTopBound(Flat.c(Fa.Flat.block(rb, o, Fl.Way.fun{d}, nf, +f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, cas}, n, rest(bs2, u2)))), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match rb:
    case Fa.Flat{bc, bs0, +u0}:
      +fn = Fa.Place.fn(o, u0)
      +bs2 = {Con{Fl.Block{fn, Fl.Way.fun{d}, nf, bc}, bs0} : List<&2, Fl.Block>}
      self.top.hold(cas, Fl.Val.fun{fn, Fl.Val.nil{}}, Fl.Op.fun{fn, cas}, n, rest(bs2, 1n+u0), senv, ke, m, r, cnt, c0, c1, cost0, cost1, ecnt, hs,
        +a => +as => +csub => +ecas =>
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)
          +hle0 : Le(List.length(&2, Fl.Atom, as), 0n) =
            (%ecas : Le(List.length(&2, Fl.Atom, _), 1n); hle1)
          %Equal.sym(List<&2, Fl.Atom>, cas, Con{a, as}, ecas) :
            Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{fn, _}, csub}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub)))
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a), Sl.Atom.exps(senv, as)}}
          +hes = K.and.i(True{}, Simple(Sl.Atom.exp(senv, a)) && ExpsSimple(Sl.Atom.exps(senv, as)), {==},
            K.and.i(Simple(Sl.Atom.exp(senv, a)), ExpsSimple(Sl.Atom.exps(senv, as)), atom.simple(senv, a, hs), atoms.simple(senv, as, hs)))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{fn, Con{a, as}}, csub}, senv, ke, m)),
            Nt.Ins.cell{Nt.Cell.fun{}, es, Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m))},
            gen.with.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.fun{fn, Con{a, as}}), c => Sl.Op.ins(Fl.Op.fun{fn, Con{a, as}}, senv, m, c))) :
            Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub)))
          +hlen : Le(Nat.add(List.length(&2, Nt.Exp, es), m), 2n+m) =
            (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), List.length(&2, Fl.Atom, as), atom.exps.len(senv, as)) :
              Le(Nat.add(2n+_, m), 2n+m);
             Li.le([List.length(&2, Fl.Atom, as), m], [Li.F{Li.V{0n}, Li.C{0n}}], Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.V{1n}}, Li.P{Li.C{2n}, Li.V{1n}}, (hle0, {==})))
          K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.fun{}, es, m, sub)),
            Nat.max(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
            cell.put.top(Nt.Cell.fun{}, es, m, sub, hes),
            max.mono(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), 2n+m, Out.top(sub), Out.top(sub),
              As.max.le(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m), 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), hlen), K.le.refl(Out.top(sub)))),
        hrest0(fn, bs2, 1n+u0), hrest1(bs2, 1n+u0), hc0, hc1)

def self.top.clo(cp: Fa.Caps, +o: Fa.Place, +d: Bool, +n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cnt: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, Caps.as(cp)) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hrest0: @+f: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{f, Fl.Val.nil{}}}, n)), senv, ke, m, r, c0),
  hrest1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n)), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1),
  hc0: Le(c0, cost0),
  hc1: Le(Nat.add(16n, c1), cost1)) ->
  SelfTopBound(Flat.c(Fa.Flat.clo(cp, o, d, n, body, rest)), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cp ecnt hle1:
    case Fa.Caps{+cas, +cenv} e0 h1:
      self.top.clo.blk(body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, d, 1n+List.length(&2, Fl.Atom, cas), cas, n, rest, senv, ke, m, r, cnt, c0, c1, cost0, cost1, e0, h1, hs, hrest0, hrest1, hc0, hc1)

def self.top.exp.blk(rb: Fa.Flat, +o: Fa.Place, +nf: Nat, +cas: List<&2, Fl.Atom>, +n: Nat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cnt: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hrest0: @+f: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{f, Fl.Val.nil{}}}, n)), senv, ke, m, r, c0),
  hrest1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n)), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1),
  hc0: Le(c0, cost0),
  hc1: Le(Nat.add(16n, c1), cost1)) ->
  SelfTopBound(Flat.c(Fa.Flat.block(rb, o, Fl.Way.exp{}, nf, +f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, cas}, n, rest(bs2, u2)))), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match rb:
    case Fa.Flat{bc, bs0, +u0}:
      +fn = Fa.Place.fn(o, u0)
      +bs2 = {Con{Fl.Block{fn, Fl.Way.exp{}, nf, bc}, bs0} : List<&2, Fl.Block>}
      self.top.hold(cas, Fl.Val.exp{fn, Fl.Val.nil{}}, Fl.Op.exp{fn, cas}, n, rest(bs2, 1n+u0), senv, ke, m, r, cnt, c0, c1, cost0, cost1, ecnt, hs,
        +a => +as => +csub => +ecas =>
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)
          +hle0 : Le(List.length(&2, Fl.Atom, as), 0n) =
            (%ecas : Le(List.length(&2, Fl.Atom, _), 1n); hle1)
          %Equal.sym(List<&2, Fl.Atom>, cas, Con{a, as}, ecas) :
            Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.exp{fn, _}, csub}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub)))
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a), Sl.Atom.exps(senv, as)}}
          +hes = K.and.i(True{}, Simple(Sl.Atom.exp(senv, a)) && ExpsSimple(Sl.Atom.exps(senv, as)), {==},
            K.and.i(Simple(Sl.Atom.exp(senv, a)), ExpsSimple(Sl.Atom.exps(senv, as)), atom.simple(senv, a, hs), atoms.simple(senv, as, hs)))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.exp{fn, Con{a, as}}, csub}, senv, ke, m)),
            Nt.Ins.cell{Nt.Cell.exp{}, es, Gen.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m))},
            gen.with.c(Sl.Code.gen(csub, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.exp{fn, Con{a, as}}), c => Sl.Op.ins(Fl.Op.exp{fn, Con{a, as}}, senv, m, c))) :
            Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub)))
          +hlen : Le(Nat.add(List.length(&2, Nt.Exp, es), m), 2n+m) =
            (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), List.length(&2, Fl.Atom, as), atom.exps.len(senv, as)) :
              Le(Nat.add(2n+_, m), 2n+m);
             Li.le([List.length(&2, Fl.Atom, as), m], [Li.F{Li.V{0n}, Li.C{0n}}], Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.V{1n}}, Li.P{Li.C{2n}, Li.V{1n}}, (hle0, {==})))
          K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.exp{}, es, m, sub)),
            Nat.max(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
            cell.put.top(Nt.Cell.exp{}, es, m, sub, hes),
            max.mono(Nat.max(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m)), 2n+m, Out.top(sub), Out.top(sub),
              As.max.le(1n+m, Nat.add(List.length(&2, Nt.Exp, es), m), 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), hlen), K.le.refl(Out.top(sub)))),
        hrest0(fn, bs2, 1n+u0), hrest1(bs2, 1n+u0), hc0, hc1)

def self.top.exp(cp: Fa.Caps, +o: Fa.Place, +n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cnt: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, Caps.as(cp)) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hrest0: @+f: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{f, Fl.Val.nil{}}}, n)), senv, ke, m, r, c0),
  hrest1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> SelfTopBound(Flat.c(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n)), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, c1),
  hc0: Le(c0, cost0),
  hc1: Le(Nat.add(16n, c1), cost1)) ->
  SelfTopBound(Flat.c(Fa.Flat.exp(cp, o, n, body, rest)), senv, ke, m, r, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cp ecnt hle1:
    case Fa.Caps{+cas, +cenv} e0 h1:
      self.top.exp.blk(body(cenv, List.length(&2, Fl.Atom, cas)), o, List.length(&2, Fl.Atom, cas), cas, n, rest, senv, ke, m, r, cnt, c0, c1, cost0, cost1, e0, h1, hs, hrest0, hrest1, hc0, hc1)

def hold.cost.eq(cnt: Nat, +xs: List<&2, By.Know>, +b: Nat, f: By.Know -> Bool -> Nat, +late: Bool) ->
  {Bool.pick(Nat, Nat.is_eq(cnt, 0n), Nat.add(b, f(By.Know.imm{}, late)), Nat.add(Nat.add(43n, By.Caps.cost(xs, 5n, 5n)), Nat.add(b, f(By.Know.loc(5n), True{})))) ==
   Nat.add(By.Hold.cost(cnt, 5n, 5n, xs), Nat.add(b, f(By.Hold.know(cnt, 5n), By.Hold.late(cnt, late)))) : Nat}:
  match cnt:
    case 0n:
      {==}
    case 1n+_:
      {==}

def open.cost.ge32(k: By.Know, +late: Bool, -costf: By.Know -> By.Know -> Bool -> Nat, +csub: Nat,
  ecsub: {costf(By.Know.loc(5n), By.Know.loc(5n), False{}) == csub : Nat},
  +a: Fl.Atom, hm: SymMatch(k, Fa.Sym.atom{a})) ->
  Le(Nat.add(32n, csub), By.Open.cost(k, 5n, 5n, late, costf)):
  match k hm:
    case By.Know.at{w} _:
      %Equal.sym(Nat, costf(By.Know.loc(5n), By.Know.loc(5n), False{}), csub, ecsub) :
        Le(Nat.add(32n, csub), Nat.add(32n, Nat.add(By.Late(late, 5n, 5n), Nat.add(Nat.mul(2n, w), _))))
      Li.le([By.Late(late, 5n, 5n), w, csub], Nil{}, Li.P{Li.C{32n}, Li.V{2n}}, Li.P{Li.C{32n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.V{2n}}}}, {==})
    case By.Know.lab{} _:
      %Equal.sym(Nat, costf(By.Know.loc(5n), By.Know.loc(5n), False{}), csub, ecsub) :
        Le(Nat.add(32n, csub), Nat.add(32n, Nat.add(By.Late(late, 5n, 5n), Nat.add(16n, _))))
      Li.le([By.Late(late, 5n, 5n), csub], Nil{}, Li.P{Li.C{32n}, Li.V{1n}}, Li.P{Li.C{32n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.nil{} _:
      %Equal.sym(Nat, costf(By.Know.loc(5n), By.Know.loc(5n), False{}), csub, ecsub) :
        Le(Nat.add(32n, csub), Nat.add(32n, Nat.add(By.Late(late, 5n, 5n), Nat.add(16n, _))))
      Li.le([By.Late(late, 5n, 5n), csub], Nil{}, Li.P{Li.C{32n}, Li.V{1n}}, Li.P{Li.C{32n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.imm{} _:
      %Equal.sym(Nat, costf(By.Know.loc(5n), By.Know.loc(5n), False{}), csub, ecsub) :
        Le(Nat.add(32n, csub), Nat.add(32n, Nat.add(By.Late(late, 5n, 5n), Nat.add(16n, _))))
      Li.le([By.Late(late, 5n, 5n), csub], Nil{}, Li.P{Li.C{32n}, Li.V{1n}}, Li.P{Li.C{32n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.list{k1, k2} e:
      Empty.absurd(Le(Nat.add(32n, csub), costf(k1, k2, late)), e)

def le.c32.add64(+oc: Nat) -> Le(32n, Nat.add(oc, 64n)):
  Li.le([oc], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==})

def self.top.open(k: By.Know, s: Fa.Sym, +n: Nat, +late: Bool,
  body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat,
  -costf: By.Know -> By.Know -> Bool -> Nat,
  +csub: Nat, +oc: Nat,
  ecsub: {costf(By.Know.loc(5n), By.Know.loc(5n), False{}) == csub : Nat},
  +eoc: {By.Open.cost(k, 5n, 5n, late, costf) == oc : Nat},
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hm: SymMatch(k, s),
  hlist: @+k1: By.Know -> @+k2: By.Know -> @+s1: Fa.Sym -> @+s2: Fa.Sym ->
    SymMatch(k1, s1) -> SymMatch(k2, s2) -> SelfTopBound(Flat.c(body(s1, s2, n)), senv, ke, m, r, costf(k1, k2, late)),
  hatom: SelfTopBound(Flat.c(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n)),
    Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, csub)) ->
  SelfTopBound(Flat.c(Fa.Flat.open(s, n, body)), senv, ke, m, r, By.Open.cost(k, 5n, 5n, late, costf)):
  match k s eoc hm:
    case By.Know.list{+k1, +k2} Fa.Sym.list{_, +s1, +s2} _ Tuple{h1, h2}:
      hlist(k1, k2, s1, s2, h1, h2)
    case +k0 Fa.Sym.atom{+a} eoc0 hm0:
      +se2 = Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)
      %Equal.sym(Nat, By.Open.cost(k0, 5n, 5n, late, costf), oc, eoc0) :
        SelfTopBound(Flat.c(Fa.Flat.with(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d})), senv, ke, m, r, _)
      +hge : Le(Nat.add(32n, csub), oc) =
        (%eoc0 : Le(Nat.add(32n, csub), _); open.cost.ge32(k0, late, costf, csub, ecsub, a, hm0))
      flat.with.top(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, senv, ke, m, r, oc,
        +c0 => ec0 =>
          +ea = Sl.Atom.exp(senv, a)
          +hea = atom.simple(senv, a, hs)
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m)), 2n+m, r)
          +o2 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub)
          +o1 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o2)
          +ho2 : Le(Out.top(o2), Nat.max(2n+m, Out.top(sub))) =
            K.le.trans(Out.top(o2), Nat.max(Nat.max(2n+m, 2n+m), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
              call.put.top([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub, K.and.i(Simple(ea), True{}, hea, {==})),
              max.mono(Nat.max(2n+m, 2n+m), 2n+m, Out.top(sub), Out.top(sub), As.max.le(2n+m, 2n+m, 2n+m, K.le.refl(2n+m), K.le.refl(2n+m)), K.le.refl(Out.top(sub))))
          +ho1 : Le(Out.top(o1), Nat.max(2n+m, Out.top(sub))) =
            K.le.trans(Out.top(o1), Nat.max(Nat.max(1n+m, 1n+m), Out.top(o2)), Nat.max(2n+m, Out.top(sub)),
              call.put.top([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o2, K.and.i(Simple(ea), True{}, hea, {==})),
              As.max.le(Nat.max(1n+m, 1n+m), Out.top(o2), Nat.max(2n+m, Out.top(sub)),
                K.le.trans(Nat.max(1n+m, 1n+m), 2n+m, Nat.max(2n+m, Out.top(sub)),
                  As.max.le(1n+m, 1n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))),
                  As.max.l(2n+m, Out.top(sub))), ho2))
          +hsub : SelfTopBound(c0, se2, ke, 2n+m, r, csub) =
            (%ec0 : SelfTopBound(_, se2, ke, 2n+m, r, csub); hatom)
          +ho1g : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)),
               Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))}},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), 0n, c => Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], c}})) :
              Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub))); ho1)
          self.top.step(Fl.Code.open{a, c0}, senv, ke, m, r, 2n, 2n, Out.top(sub), csub, oc,
            ho1g, hsub, le.c32.add64(oc), hge))
    case By.Know.at{+w} Fa.Sym.list{+i, +s1, +s2} _ e:
      Empty.absurd(SelfTopBound(Flat.c(Fa.Flat.open(Fa.Sym.list{i, s1, s2}, n, body)), senv, ke, m, r, By.Open.cost(By.Know.at{w}, 5n, 5n, late, costf)), e)
    case By.Know.lab{} Fa.Sym.list{+i, +s1, +s2} _ e:
      Empty.absurd(SelfTopBound(Flat.c(Fa.Flat.open(Fa.Sym.list{i, s1, s2}, n, body)), senv, ke, m, r, By.Open.cost(By.Know.lab{}, 5n, 5n, late, costf)), e)
    case By.Know.nil{} Fa.Sym.list{+i, +s1, +s2} _ e:
      Empty.absurd(SelfTopBound(Flat.c(Fa.Flat.open(Fa.Sym.list{i, s1, s2}, n, body)), senv, ke, m, r, By.Open.cost(By.Know.nil{}, 5n, 5n, late, costf)), e)
    case By.Know.imm{} Fa.Sym.list{+i, +s1, +s2} _ e:
      Empty.absurd(SelfTopBound(Flat.c(Fa.Flat.open(Fa.Sym.list{i, s1, s2}, n, body)), senv, ke, m, r, By.Open.cost(By.Know.imm{}, 5n, 5n, late, costf)), e)

def self.top.apart(x: Fl.Atom, +bs: List<&2, Fl.Block>, +u: Nat, body: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat,
  hloc: @+l: Nat -> {x == Fl.Atom.loc{l} : Fl.Atom} -> SelfTopBound(Flat.c(body(Unit{})), senv, ke, m, r, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.apart(x, bs, u, body)), senv, ke, m, r, cost):
  match x hloc:
    case Fl.Atom.loc{+l} g:
      g(l, {==})
    case Fl.Atom.imm{_} _:
      self.top.stuck(senv, ke, m, r, cost)

def ins.if.simple.top16(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Nat.mul(16n, Out.top(Cd.Ins.code(a, n, q))), Nat.max(ta, Nat.mul(16n, Out.top(q)))),
  hb: Le(Nat.mul(16n, Out.top(Cd.Ins.code(b, n, r))), Nat.max(tb, Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r))), Nat.max(Nat.max(Nat.mul(16n, 1n+n), Nat.max(ta, tb)), Nat.mul(16n, Out.top(r)))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  +M = Nat.max(Nat.mul(16n, 1n+n), Nat.max(ta, tb))
  +R = Nat.max(M, Nat.mul(16n, Out.top(r)))
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Nat.mul(16n, Out.top(_)), R)
  +hm : Le(Nat.mul(16n, Out.top(m)), R) =
    K.le.trans(Nat.mul(16n, Out.top(m)), Nat.max(tb, Nat.mul(16n, Out.top(r))), R, hb,
      max.mono(tb, M, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
        K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(Nat.mul(16n, 1n+n), Nat.max(ta, tb))), K.le.refl(Nat.mul(16n, Out.top(r)))))
  +hh : Le(Nat.mul(16n, Out.top(h)), R) =
    K.le.trans(Nat.mul(16n, Out.top(h)), Nat.max(ta, Nat.mul(16n, Out.top(m))), R, ha(m),
      As.max.le(ta, Nat.mul(16n, Out.top(m)), R,
        K.le.trans(ta, M, R, K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(Nat.mul(16n, 1n+n), Nat.max(ta, tb))), As.max.l(M, Nat.mul(16n, Out.top(r)))),
        hm))
  +hqy : Le(Out.top(qy), Nat.max(1n+n, Out.top(h))) =
    (%simple.next.true(x, n, hx) : Le(Out.top(qy), Nat.max(1n+_, Out.top(h)));
     %steps.top(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h) : Le(Out.top(qy), Nat.max(1n+u, _));
     simple.need.top(y, ok, u, st, hy))
  K.le.trans(Nat.mul(16n, Out.top(qy)), Nat.mul(16n, Nat.max(1n+n, Out.top(h))), R,
    Li.le([Out.top(qy), Nat.max(1n+n, Out.top(h))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (hqy, {==})),
    mul16.max.le(1n+n, Out.top(h), R,
      K.le.trans(Nat.mul(16n, 1n+n), M, R, As.max.l(Nat.mul(16n, 1n+n), Nat.max(ta, tb)), As.max.l(M, Nat.mul(16n, Out.top(r)))), hh))

def ins.if.seen.top16(+o: Nt.Test, +t: Sl.Tree, +l: Nat, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  ha: @+q: Cd.Out -> Le(Nat.mul(16n, Out.top(Cd.Ins.code(a, n, q))), Nat.max(ta, Nat.mul(16n, Out.top(q)))),
  hb: Le(Nat.mul(16n, Out.top(Cd.Ins.code(b, n, r))), Nat.max(tb, Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{o, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), a, b}, n, r))),
    Nat.max(Nat.max(Nat.mul(16n, 2n+n), Nat.max(ta, tb)), Nat.mul(16n, Out.top(r)))):
  +e = Sl.Exp.seen(t, Nt.Exp.loc{l})
  +u = Cd.Exp.next(e, True{}, n)
  +ok = Cd.Exp.ok2(e, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  +M = Nat.max(Nat.mul(16n, 2n+n), Nat.max(ta, tb))
  +R = Nat.max(M, Nat.mul(16n, Out.top(r)))
  +hm : Le(Nat.mul(16n, Out.top(m)), R) =
    K.le.trans(Nat.mul(16n, Out.top(m)), Nat.max(tb, Nat.mul(16n, Out.top(r))), R, hb,
      max.mono(tb, M, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
        K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(Nat.mul(16n, 2n+n), Nat.max(ta, tb))), K.le.refl(Nat.mul(16n, Out.top(r)))))
  +hh : Le(Nat.mul(16n, Out.top(h)), R) =
    K.le.trans(Nat.mul(16n, Out.top(h)), Nat.max(ta, Nat.mul(16n, Out.top(m))), R, ha(m),
      As.max.le(ta, Nat.mul(16n, Out.top(m)), R,
        K.le.trans(ta, M, R, K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(Nat.mul(16n, 2n+n), Nat.max(ta, tb))), As.max.l(M, Nat.mul(16n, Out.top(r)))),
        hm))
  +hqy0 : Le(Out.top(qy), Nat.max(2n+n, Out.top(h))) =
    K.le.trans(Out.top(qy), Nat.max(1n+u, Out.top(st)), Nat.max(2n+n, Out.top(h)),
      simple.need.top(Sl.Exp.any(), ok, u, st, {==}),
      (%Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+u, _), Nat.max(2n+n, Out.top(h)));
       max.mono(1n+u, 2n+n, Out.top(h), Out.top(h), exp.next.le(e, True{}, n), K.le.refl(Out.top(h)))))
  +ho : Le(Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(2n+n, Out.top(h))) =
    K.le.trans(Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(1n+n, Out.top(qy)), Nat.max(2n+n, Out.top(h)),
      seen.need.top(t, l, n, qy),
      As.max.le(1n+n, Out.top(qy), Nat.max(2n+n, Out.top(h)),
        K.le.trans(1n+n, 2n+n, Nat.max(2n+n, Out.top(h)), K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.l(2n+n, Out.top(h))), hqy0))
  K.le.trans(Nat.mul(16n, Out.top(Cd.Exp.need(e, True{}, n, qy))), Nat.mul(16n, Nat.max(2n+n, Out.top(h))), R,
    Li.le([Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(2n+n, Out.top(h))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (ho, {==})),
    mul16.max.le(2n+n, Out.top(h), R,
      K.le.trans(Nat.mul(16n, 2n+n), M, R, As.max.l(Nat.mul(16n, 2n+n), Nat.max(ta, tb)), As.max.l(M, Nat.mul(16n, Out.top(r)))), hh))

def arm.ins.top16(only: Bool, +j: List<&2, Word(8n)>, +r0: Nat, +t: Sl.Tree, +l: Nat, +ch: Nt.Ins, +cm: Nt.Ins, +n: Nat, +r: Cd.Out, +th: Nat, +tm: Nat,
  hh: @+q: Cd.Out -> Le(Nat.mul(16n, Out.top(Cd.Ins.code(ch, n, q))), Nat.max(th, Nat.mul(16n, Out.top(q)))),
  hm: Le(Nat.mul(16n, Out.top(Cd.Ins.code(cm, n, r))), Nat.max(tm, Nat.mul(16n, Out.top(r))))) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Sl.Arm.ins(only, j, r0, Sl.Exp.seen(t, Nt.Exp.loc{l}), ch, Sl.Ins.stuck(), cm), n, r))),
    Nat.max(Nat.max(Nat.mul(16n, 2n+n), Nat.max(th, tm)), Nat.mul(16n, Out.top(r)))):
  match only:
    case True{}:
      ins.if.seen.top16(Nt.Test.exact{j, r0}, t, l, ch, cm, n, r, th, tm, hh, hm)
    case False{}:
      h2 : @+q: Cd.Out -> Le(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, n, q))),
        Nat.max(Nat.max(Nat.mul(16n, 2n+n), th), Nat.mul(16n, Out.top(q)))) =
        +q => K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, n, q))),
          Nat.max(Nat.max(Nat.mul(16n, 2n+n), Nat.max(th, 0n)), Nat.mul(16n, Out.top(q))),
          Nat.max(Nat.max(Nat.mul(16n, 2n+n), th), Nat.mul(16n, Out.top(q))),
          ins.if.seen.top16(Nt.Test.count{j, r0}, t, l, ch, Sl.Ins.stuck(), n, q, th, 0n, hh,
            (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, q)), Out.top(q), ins.stuck.top(n, q)) : Le(Nat.mul(16n, _), Nat.max(0n, Nat.mul(16n, Out.top(q)))); As.max.r(0n, Nat.mul(16n, Out.top(q))))),
          max.mono(Nat.max(Nat.mul(16n, 2n+n), Nat.max(th, 0n)), Nat.max(Nat.mul(16n, 2n+n), th), Nat.mul(16n, Out.top(q)), Nat.mul(16n, Out.top(q)),
            max.mono(Nat.mul(16n, 2n+n), Nat.mul(16n, 2n+n), Nat.max(th, 0n), th, K.le.refl(Nat.mul(16n, 2n+n)), As.max.le(th, 0n, th, K.le.refl(th), K.le.of_zero(th))), K.le.refl(Nat.mul(16n, Out.top(q)))))
      +M = Nat.max(Nat.mul(16n, 2n+n), Nat.max(th, tm))
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, n, r))),
        Nat.max(Nat.max(Nat.mul(16n, 2n+n), Nat.max(Nat.max(Nat.mul(16n, 2n+n), th), tm)), Nat.mul(16n, Out.top(r))),
        Nat.max(M, Nat.mul(16n, Out.top(r))),
        ins.if.seen.top16(Nt.Test.ctor{j}, t, l, Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, n, r, Nat.max(Nat.mul(16n, 2n+n), th), tm, h2, hm),
        max.mono(Nat.max(Nat.mul(16n, 2n+n), Nat.max(Nat.max(Nat.mul(16n, 2n+n), th), tm)), M, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          As.max.le(Nat.mul(16n, 2n+n), Nat.max(Nat.max(Nat.mul(16n, 2n+n), th), tm), M, As.max.l(Nat.mul(16n, 2n+n), Nat.max(th, tm)),
            As.max.le(Nat.max(Nat.mul(16n, 2n+n), th), tm, M,
              As.max.le(Nat.mul(16n, 2n+n), th, M, As.max.l(Nat.mul(16n, 2n+n), Nat.max(th, tm)), K.le.trans(th, Nat.max(th, tm), M, As.max.l(th, tm), As.max.r(Nat.mul(16n, 2n+n), Nat.max(th, tm)))),
              K.le.trans(tm, Nat.max(th, tm), M, As.max.r(th, tm), As.max.r(Nat.mul(16n, 2n+n), Nat.max(th, tm))))),
          K.le.refl(Nat.mul(16n, Out.top(r)))))

def self.top.split.go(st: Bool, +q: Bool, +x: Fl.Atom, +c0: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hd: Le(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), Gen.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m)), Sl.Ins.stuck()}, 1n+m, r))),
    Nat.max(Nat.add(Nat.mul(16n, 1n+m), Nat.add(csub, 64n)), Nat.mul(16n, Out.top(r)))),
  hc: Le(Nat.add(16n, csub), cost)) ->
  SelfTopBound(Fa.Split.code.if(st, q, x, c0), senv, ke, m, r, cost):
  match st:
    case True{}:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +d : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), Gen.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m)), Sl.Ins.stuck()}
      +h1 : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), m, r)), Nat.max(1n+m, Out.top(Cd.Ins.code(d, 1n+m, r)))) =
        (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), Nt.Ins.let{ex, d},
           gen.with.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m), 0n, c => Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c, Sl.Ins.stuck()}})) :
          Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(1n+m, Out.top(Cd.Ins.code(d, 1n+m, r))));
         simple.put.top(ex, m, m, Cd.Ins.code(d, 1n+m, r), hex))
      self.top.step(Fl.Code.pair{q, x, c0}, senv, ke, m, r, 1n, 1n, Out.top(Cd.Ins.code(d, 1n+m, r)), csub, cost,
        h1, hd, Li.le([cost], Nil{}, Li.C{16n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}), hc)
    case False{}:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +d : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), Gen.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m)), Sl.Ins.stuck()}
      +h1 : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), m, r)), Nat.max(1n+m, Out.top(Cd.Ins.code(d, 1n+m, r)))) =
        (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), Sl.Ins.pair(ex, d),
           gen.with.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m), Fl.Split.room(), c => Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c, Sl.Ins.stuck()}))) :
          Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(1n+m, Out.top(Cd.Ins.code(d, 1n+m, r))));
         ins.fix1.top(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), d, m, r, hex, hex))
      self.top.step(Fl.Code.split{q, x, c0}, senv, ke, m, r, 1n, 1n, Out.top(Cd.Ins.code(d, 1n+m, r)), csub, cost,
        h1, hd, Li.le([cost], Nil{}, Li.C{16n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}), hc)

def self.top.split.if(st: Bool, +q: Bool, +x: Fl.Atom, +c0: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hsub: @+q0: Cd.Out -> SelfTopBound(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m, q0, csub),
  hc: Le(Nat.add(16n, csub), cost)) ->
  SelfTopBound(Fa.Split.code.if(st, q, x, c0), senv, ke, m, r, cost):
  +sub_ins = Gen.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m))
  +d : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
  +ta = Nat.add(Nat.mul(16n, 1n+m), Nat.add(csub, 64n))
  +hd0 = ins.if.simple.top16(Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), 1n+m, r, ta, 0n, {==}, {==}, hsub,
    (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r)), Out.top(r), ins.stuck.top(1n+m, r)) : Le(Nat.mul(16n, _), Nat.max(0n, Nat.mul(16n, Out.top(r)))); As.max.r(0n, Nat.mul(16n, Out.top(r)))))
  +hd : Le(Nat.mul(16n, Out.top(Cd.Ins.code(d, 1n+m, r))), Nat.max(Nat.add(Nat.mul(16n, 1n+m), Nat.add(csub, 64n)), Nat.mul(16n, Out.top(r)))) =
    K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(d, 1n+m, r))),
      Nat.max(Nat.max(Nat.mul(16n, 2n+m), Nat.max(ta, 0n)), Nat.mul(16n, Out.top(r))),
      Nat.max(ta, Nat.mul(16n, Out.top(r))), hd0,
      max.mono(Nat.max(Nat.mul(16n, 2n+m), Nat.max(ta, 0n)), ta, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
        As.max.le(Nat.mul(16n, 2n+m), Nat.max(ta, 0n), ta,
          Li.le([m, csub], Nil{}, Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==}),
          As.max.le(ta, 0n, ta, K.le.refl(ta), K.le.of_zero(ta))),
        K.le.refl(Nat.mul(16n, Out.top(r)))))
  self.top.split.go(st, q, x, c0, senv, ke, m, r, csub, cost, hs, hd, hc)

def self.top.test.if(ok: Bool, body: Unit -> Fa.Flat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  hb: SelfTopBound(Flat.c(body(Unit{})), senv, ke, m, r, csub),
  hle: Le(csub, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.if(ok, body, z => Fa.Flat.stuck(bs, u))), senv, ke, m, r, cost):
  match ok:
    case True{}:
      self.top.up(Flat.c(body(Unit{})), senv, ke, m, r, csub, cost, hb, hle)
    case False{}:
      self.top.stuck(senv, ke, m, r, cost)

def self.top.test(x: Fl.Atom, ok: Fl.Val -> Bool, +bs: List<&2, Fl.Block>, +u: Nat,
  body: Unit -> Fa.Flat, f: Fl.Code -> Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  hb: SelfTopBound(Flat.c(body(Unit{})), senv, ke, m, r, csub),
  hwrap: @+c0: Fl.Code -> {Flat.c(body(Unit{})) == c0 : Fl.Code} -> SelfTopBound(f(c0), senv, ke, m, r, cost),
  hle: Le(csub, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.test(x, ok, bs, u, body, f)), senv, ke, m, r, cost):
  match x:
    case Fl.Atom.loc{_}:
      flat.with.top(body(Unit{}), f, senv, ke, m, r, cost, hwrap)
    case Fl.Atom.imm{+v}:
      self.top.test.if(ok(v), body, bs, u, senv, ke, m, r, csub, cost, hb, hle)

def self.top.if2(ok: Bool, h: Unit -> Fa.Flat, m0: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat, +cost: Nat,
  hh: SelfTopBound(Flat.c(h(Unit{})), senv, ke, m, r, ch),
  hm: SelfTopBound(Flat.c(m0(Unit{})), senv, ke, m, r, cm),
  hleh: Le(ch, cost), hlem: Le(cm, cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.if(ok, h, m0)), senv, ke, m, r, cost):
  match ok:
    case True{}:
      self.top.up(Flat.c(h(Unit{})), senv, ke, m, r, ch, cost, hh, hleh)
    case False{}:
      self.top.up(Flat.c(m0(Unit{})), senv, ke, m, r, cm, cost, hm, hlem)

def self.top.mat.both(+a: Fl.Atom, +j: List<&2, Word(8n)>, +r1: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(r1), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(next(bs2, u2)), senv, ke, m, q, cm_cost),
  +hle: Le(Nat.max(ch_cost, cm_cost), cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.or(r1, next, ch => cm => Fl.Code.mat{a, j, ch, cm})), senv, ke, m, r, cost):
  flat.or.top(r1, next, ch => cm => Fl.Code.mat{a, j, ch, cm}, senv, ke, m, r, cost,
    +bs2 => +u2 => +c1 => +c2 => ec1 => ec2 =>
      +ea = Sl.Atom.exp(senv, a)
      +hea = atom.simple(senv, a, hs)
      +i1 = Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +i2 = Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +t1 = Nat.add(Nat.mul(16n, m), Nat.add(ch_cost, 64n))
      +t2 = Nat.add(Nat.mul(16n, m), Nat.add(cm_cost, 64n))
      +T = Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n))
      +h2 : Le(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), i2, Sl.Ins.stuck()}, m, r))),
               Nat.max(Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n)), Nat.mul(16n, Out.top(r)))) =
        ins.if.simple.top16(Nt.Test.is_lab{}, ea, Sl.Exp.any(), i2, Sl.Ins.stuck(), m, r, t2, 0n, hea, {==},
          +q => (%ec2 : SelfTopBound(_, senv, ke, m, q, cm_cost); hm(bs2, u2, q)),
          (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Out.top(r), ins.stuck.top(m, r)) : Le(Nat.mul(16n, _), Nat.max(0n, Nat.mul(16n, Out.top(r)))); As.max.r(0n, Nat.mul(16n, Out.top(r)))))
      +h1 = ins.if.simple.top16(Nt.Test.lab{j}, ea, Sl.Exp.any(), i1, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), i2, Sl.Ins.stuck()},
        m, r, t1, Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n)), hea, {==},
        +q => (%ec1 : SelfTopBound(_, senv, ke, m, q, ch_cost); hh(q)), h2)
      +ht1 : Le(t1, T) = Li.le([m, ch_cost, Nat.max(ch_cost, cm_cost), cost], [Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{3n}, Li.C{64n}}}, (As.max.l(ch_cost, cm_cost), (hle, {==})))
      +ht2 : Le(t2, T) = Li.le([m, cm_cost, Nat.max(ch_cost, cm_cost), cost], [Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{3n}, Li.C{64n}}}, (As.max.r(ch_cost, cm_cost), (hle, {==})))
      +hm1 : Le(Nat.mul(16n, 1n+m), T) = Li.le([m, cost], Nil{}, Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==})
      %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.mat{a, j, c1, c2}, senv, ke, m)),
        Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), i1, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), i2, Sl.Ins.stuck()}},
        gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), x1 => x2 => Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), x1, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), x2, Sl.Ins.stuck()}})) :
        Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(16n, Out.top(r))))
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), i1, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), i2, Sl.Ins.stuck()}}, m, r))),
        Nat.max(Nat.max(Nat.mul(16n, 1n+m), Nat.max(t1, Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n)))), Nat.mul(16n, Out.top(r))),
        Nat.max(T, Nat.mul(16n, Out.top(r))), h1,
        max.mono(Nat.max(Nat.mul(16n, 1n+m), Nat.max(t1, Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n)))), T, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          As.max.le(Nat.mul(16n, 1n+m), Nat.max(t1, Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n))), T, hm1,
            As.max.le(t1, Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, 0n)), T, ht1,
              As.max.le(Nat.mul(16n, 1n+m), Nat.max(t2, 0n), T, hm1, As.max.le(t2, 0n, T, ht2, K.le.of_zero(T))))),
          K.le.refl(Nat.mul(16n, Out.top(r))))))

# SymClass: 5-case classifier for SymMatch(k, s)
# ----------------------------------------------

type SymClass is Data:
  SymClass.at{w: Nat, l: Nat, hw: Le(2n, w)}
  SymClass.list{k1: By.Know, k2: By.Know, l: Nat, s1: Fa.Sym, s2: Fa.Sym, h1: SymMatch(k1, s1), h2: SymMatch(k2, s2)}
  SymClass.lab{j: List<&2, Word(8n)>}
  SymClass.nil{}
  SymClass.imm{v: Fl.Val}

def SymClass.k(c: SymClass) -> By.Know:
  match c:
    case SymClass.at{w, _, _}:
      By.Know.at{w}
    case SymClass.list{k1, k2, _, _, _, _, _}:
      By.Know.list{k1, k2}
    case SymClass.lab{_}:
      By.Know.lab{}
    case SymClass.nil{}:
      By.Know.nil{}
    case SymClass.imm{_}:
      By.Know.imm{}

def SymClass.s(c: SymClass) -> Fa.Sym:
  match c:
    case SymClass.at{_, l, _}:
      Fa.Sym.atom{Fl.Atom.loc{l}}
    case SymClass.list{_, _, l, s1, s2, _, _}:
      Fa.Sym.list{l, s1, s2}
    case SymClass.lab{j}:
      Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}}
    case SymClass.nil{}:
      Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}
    case SymClass.imm{v}:
      Fa.Sym.atom{Fl.Atom.imm{v}}

def SymEq(+k: By.Know, +s: Fa.Sym) -> Data:
  Sigma<&2, &2, SymClass, c => K.P2({k == SymClass.k(c) : By.Know}, {s == SymClass.s(c) : Fa.Sym})>

def sym.classify(k: By.Know, s: Fa.Sym, hm: SymMatch(k, s)) -> SymEq(k, s):
  match k s hm:
    case By.Know.at{w} Fa.Sym.atom{Fl.Atom.loc{l}} hw:
      (SymClass.at{w, l, hw}, ({==}, {==}))
    case By.Know.list{k1, k2} Fa.Sym.list{l, s1, s2} Tuple{h1, h2}:
      (SymClass.list{k1, k2, l, s1, s2, h1, h2}, ({==}, {==}))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{j}}} _:
      (SymClass.lab{j}, ({==}, {==}))
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} _:
      (SymClass.nil{}, ({==}, {==}))
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{v}} _:
      (SymClass.imm{v}, ({==}, {==}))
    case By.Know.at{+w} Fa.Sym.atom{Fl.Atom.imm{+v}} e:
      Empty.absurd(SymEq(By.Know.at{w}, Fa.Sym.atom{Fl.Atom.imm{v}}), e)
    case By.Know.at{+w} Fa.Sym.list{+l, +s1, +s2} e:
      Empty.absurd(SymEq(By.Know.at{w}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.list{+k1, +k2} Fa.Sym.atom{+a} e:
      Empty.absurd(SymEq(By.Know.list{k1, k2}, Fa.Sym.atom{a}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{+l}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{x1, x2}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{+x1}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{x1}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{+x1}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{x1}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{+x1}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{x1}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{x1, x2}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{x1, x2}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{x1, x2}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{+x1, +x2, +x3}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{x1, x2, x3}}}), e)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{x1, x2}}}), e)
    case By.Know.lab{} Fa.Sym.list{+l, +s1, +s2} e:
      Empty.absurd(SymEq(By.Know.lab{}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{+l}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+x1}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{x1}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{x1, x2}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{+x1}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{x1}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{+x1}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{x1}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{+x1}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{x1}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{x1, x2}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{x1, x2}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{x1, x2}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{+x1, +x2, +x3}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{x1, x2, x3}}}), e)
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{+x1, +x2}}} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{x1, x2}}}), e)
    case By.Know.nil{} Fa.Sym.list{+l, +s1, +s2} e:
      Empty.absurd(SymEq(By.Know.nil{}, Fa.Sym.list{l, s1, s2}), e)
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{+l}} e:
      Empty.absurd(SymEq(By.Know.imm{}, Fa.Sym.atom{Fl.Atom.loc{l}}), e)
    case By.Know.imm{} Fa.Sym.list{+l, +s1, +s2} e:
      Empty.absurd(SymEq(By.Know.imm{}, Fa.Sym.list{l, s1, s2}), e)

def self.top.mat.imm(v: Fl.Val, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), senv, ke, m, r,
    By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost)):
  match v:
    case Fl.Val.lab{+j0}:
      +mc = By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost)
      self.top.if2(Sd.Name.is_eq(j0, j), fh, z => fm(bs, u), senv, ke, m, r, ch_cost, cm_cost, mc, hh(r), hm(bs, u, r),
        Li.le([By.Late(late, 5n, 5n), ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}),
        Li.le([By.Late(late, 5n, 5n), ch_cost, cm_cost], Nil{}, Li.V{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}))
    case Fl.Val.rfl{}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.opq{}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.nil{}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.ctor{_, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.odd{_}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.nat{_}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.u32{_}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.word{_, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.fun{_, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.exp{_, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.tup{_, _, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))
    case Fl.Val.con{_, _}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.imm{}, 5n, 5n, late, ch_cost, cm_cost))

def self.top.mat.cls(cl: SymClass, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.mat(Fa.Sym.at(SymClass.s(cl)), j, bs, u, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fa.Sym.at(SymClass.s(cl)), j, ch, cm}))), senv, ke, m, r,
    By.Mat.cost(SymClass.k(cl), 5n, 5n, late, ch_cost, cm_cost)):
  match cl:
    case SymClass.lab{+j0}:
      self.top.if2(Sd.Name.is_eq(j0, j), fh, z => fm(bs, u), senv, ke, m, r, ch_cost, cm_cost, Nat.max(ch_cost, cm_cost),
        hh(r), hm(bs, u, r), As.max.l(ch_cost, cm_cost), As.max.r(ch_cost, cm_cost))
    case SymClass.at{+w, +l, _}:
      +mc = By.Mat.cost(By.Know.at{w}, 5n, 5n, late, ch_cost, cm_cost)
      +hle : Le(Nat.max(ch_cost, cm_cost), mc) = As.max.le(ch_cost, cm_cost, mc,
        Li.le([By.Late(late, 5n, 5n), w, ch_cost, cm_cost], Nil{}, Li.V{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}),
        Li.le([By.Late(late, 5n, 5n), w, ch_cost, cm_cost], Nil{}, Li.V{3n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}))
      self.top.mat.both(Fl.Atom.loc{l}, j, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, mc, hs, hh, hm, hle)
    case SymClass.list{+k1, +k2, +l, _, _, _, _}:
      +mc = By.Mat.cost(By.Know.list{k1, k2}, 5n, 5n, late, ch_cost, cm_cost)
      +hle : Le(Nat.max(ch_cost, cm_cost), mc) = As.max.le(ch_cost, cm_cost, mc,
        Li.le([By.Late(late, 5n, 5n), ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{12n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}),
        Li.le([By.Late(late, 5n, 5n), ch_cost, cm_cost], Nil{}, Li.V{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{12n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}))
      self.top.mat.both(Fl.Atom.loc{l}, j, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, mc, hs, hh, hm, hle)
    case SymClass.nil{}:
      self.top.stuck(senv, ke, m, r, By.Mat.cost(By.Know.nil{}, 5n, 5n, late, ch_cost, cm_cost))
    case SymClass.imm{+v}:
      self.top.mat.imm(v, j, bs, u, late, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hh, hm)

def self.top.mat.go(+k: By.Know, +s: Fa.Sym, se: SymEq(k, s), +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm}))), senv, ke, m, r,
    By.Mat.cost(k, 5n, 5n, late, ch_cost, cm_cost)):
  (+cl, (ek, es)) = se
  %Equal.sym(By.Know, k, SymClass.k(cl), ek) :
    SelfTopBound(Flat.c(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, fh, z => fm(bs, u),
      z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm}))), senv, ke, m, r, By.Mat.cost(_, 5n, 5n, late, ch_cost, cm_cost))
  %Equal.sym(Fa.Sym, s, SymClass.s(cl), es) :
    SelfTopBound(Flat.c(Fa.Flat.mat(Fa.Sym.at(_), j, bs, u, fh, z => fm(bs, u),
      z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fa.Sym.at(_), j, ch, cm}))), senv, ke, m, r, By.Mat.cost(SymClass.k(cl), 5n, 5n, late, ch_cost, cm_cost))
  self.top.mat.cls(cl, j, bs, u, late, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm)

def self.top.mat(+k: By.Know, +s: Fa.Sym, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hm_sym: SymMatch(k, s),
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm}))), senv, ke, m, r,
    By.Mat.cost(k, 5n, 5n, late, ch_cost, cm_cost)):
  self.top.mat.go(k, s, sym.classify(k, s, hm_sym), j, bs, u, late, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm)

def self.top.more.both(+a: Fl.Atom, +r1: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(r1), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(next(bs2, u2)), senv, ke, m, q, cm_cost),
  +hle: Le(Nat.max(ch_cost, cm_cost), cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.or(r1, next, ch => cm => Fl.Code.more{a, ch, cm})), senv, ke, m, r, cost):
  flat.or.top(r1, next, ch => cm => Fl.Code.more{a, ch, cm}, senv, ke, m, r, cost,
    +bs2 => +u2 => +c1 => +c2 => ec1 => ec2 =>
      +ea = Sl.Atom.exp(senv, a)
      +hea = atom.simple(senv, a, hs)
      +i1 = Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +i2 = Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +t1 = Nat.add(Nat.mul(16n, m), Nat.add(ch_cost, 64n))
      +t2 = Nat.add(Nat.mul(16n, m), Nat.add(cm_cost, 64n))
      +T = Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n))
      +h1 = ins.if.simple.top16(Nt.Test.nil{}, ea, Sl.Exp.any(), i2, i1, m, r, t2, t1, hea, {==},
        +q => (%ec2 : SelfTopBound(_, senv, ke, m, q, cm_cost); hm(bs2, u2, q)),
        (%ec1 : SelfTopBound(_, senv, ke, m, r, ch_cost); hh(r)))
      +ht1 : Le(t1, T) = Li.le([m, ch_cost, Nat.max(ch_cost, cm_cost), cost], [Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{3n}, Li.C{64n}}}, (As.max.l(ch_cost, cm_cost), (hle, {==})))
      +ht2 : Le(t2, T) = Li.le([m, cm_cost, Nat.max(ch_cost, cm_cost), cost], [Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{3n}, Li.C{64n}}}, (As.max.r(ch_cost, cm_cost), (hle, {==})))
      +hm1 : Le(Nat.mul(16n, 1n+m), T) = Li.le([m, cost], Nil{}, Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==})
      %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.more{a, c1, c2}, senv, ke, m)),
        Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), i2, i1},
        gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), x1 => x2 => Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), x2, x1})) :
        Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(16n, Out.top(r))))
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), i2, i1}, m, r))),
        Nat.max(Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, t1)), Nat.mul(16n, Out.top(r))),
        Nat.max(T, Nat.mul(16n, Out.top(r))), h1,
        max.mono(Nat.max(Nat.mul(16n, 1n+m), Nat.max(t2, t1)), T, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          As.max.le(Nat.mul(16n, 1n+m), Nat.max(t2, t1), T, hm1, As.max.le(t2, t1, T, ht2, ht1)),
          K.le.refl(Nat.mul(16n, Out.top(r))))))

def self.top.more.imm.go(v: Fl.Val, +bs: List<&2, Fl.Block>, +u: Nat,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost),
  +hle: Le(Nat.max(ch_cost, cm_cost), Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))))) ->
  SelfTopBound(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, ke, m, r,
    Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost)))):
  match v:
    case Fl.Val.nil{}:
      self.top.up(Flat.c(fm(bs, u)), senv, ke, m, r, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hm(bs, u, r),
        Li.le([ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{21n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}))
    case Fl.Val.lab{+x1}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.lab{x1}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.rfl{}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.rfl{}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.opq{}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.opq{}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.ctor{+x1, +x2}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.ctor{x1, x2}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.odd{+x1}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.odd{x1}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.nat{+x1}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.nat{x1}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.u32{+x1}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.u32{x1}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.word{+x1, +x2}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.word{x1, x2}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.fun{+x1, +x2}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.fun{x1, x2}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.exp{+x1, +x2}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.exp{x1, x2}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.tup{+x1, +x2, +x3}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.tup{x1, x2, x3}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)
    case Fl.Val.con{+x1, +x2}:
      self.top.more.both(Fl.Atom.imm{Fl.Val.con{x1, x2}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost))), hs, hh, hm, hle)

def self.top.more.imm(v: Fl.Val, +bs: List<&2, Fl.Block>, +u: Nat,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, ke, m, r,
    Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost)))):
  +mc = Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost)))
  +hle : Le(Nat.max(ch_cost, cm_cost), mc) = As.max.le(ch_cost, cm_cost, mc,
    Li.le([ch_cost, cm_cost], Nil{}, Li.V{0n}, Li.P{Li.C{21n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
    Li.le([ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{21n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}))
  self.top.more.imm.go(v, bs, u, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm, hle)

def self.top.more.cls(cl: SymClass, +bs: List<&2, Fl.Block>, +u: Nat,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.more(SymClass.s(cl), fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fa.Sym.at(SymClass.s(cl)), ch, cm}))), senv, ke, m, r,
    By.More.cost(SymClass.k(cl), 5n, ch_cost, cm_cost)):
  match cl:
    case SymClass.list{_, _, _, _, _, _, _}:
      hh(r)
    case SymClass.nil{}:
      hm(bs, u, r)
    case SymClass.at{+w, +l, _}:
      +mc = Nat.add(13n, Nat.add(w, Nat.add(ch_cost, cm_cost)))
      +hle : Le(Nat.max(ch_cost, cm_cost), mc) = As.max.le(ch_cost, cm_cost, mc,
        Li.le([w, ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==}),
        Li.le([w, ch_cost, cm_cost], Nil{}, Li.V{2n}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==}))
      self.top.more.both(Fl.Atom.loc{l}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, mc, hs, hh, hm, hle)
    case SymClass.lab{+j0}:
      +mc = Nat.add(13n, Nat.add(8n, Nat.add(ch_cost, cm_cost)))
      +hle : Le(Nat.max(ch_cost, cm_cost), mc) = As.max.le(ch_cost, cm_cost, mc,
        Li.le([ch_cost, cm_cost], Nil{}, Li.V{0n}, Li.P{Li.C{21n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
        Li.le([ch_cost, cm_cost], Nil{}, Li.V{1n}, Li.P{Li.C{21n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==}))
      self.top.more.both(Fl.Atom.imm{Fl.Val.lab{j0}}, fh(Unit{}), fm, senv, ke, m, r, ch_cost, cm_cost, mc, hs, hh, hm, hle)
    case SymClass.imm{+v}:
      self.top.more.imm(v, bs, u, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm)

def self.top.more.go(+k: By.Know, +s: Fa.Sym, se: SymEq(k, s), +bs: List<&2, Fl.Block>, +u: Nat,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.more(s, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}))), senv, ke, m, r,
    By.More.cost(k, 5n, ch_cost, cm_cost)):
  (+cl, (ek, es)) = se
  %Equal.sym(By.Know, k, SymClass.k(cl), ek) :
    SelfTopBound(Flat.c(Fa.Flat.more(s, fh, z => fm(bs, u),
      z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}))), senv, ke, m, r, By.More.cost(_, 5n, ch_cost, cm_cost))
  %Equal.sym(Fa.Sym, s, SymClass.s(cl), es) :
    SelfTopBound(Flat.c(Fa.Flat.more(_, fh, z => fm(bs, u),
      z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fa.Sym.at(_), ch, cm}))), senv, ke, m, r, By.More.cost(SymClass.k(cl), 5n, ch_cost, cm_cost))
  self.top.more.cls(cl, bs, u, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm)

def self.top.more(+k: By.Know, +s: Fa.Sym, +bs: List<&2, Fl.Block>, +u: Nat,
  fh: Unit -> Fa.Flat, fm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch_cost: Nat, +cm_cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hm_sym: SymMatch(k, s),
  hh: @+q: Cd.Out -> SelfTopBound(Flat.c(fh(Unit{})), senv, ke, m, q, ch_cost),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> SelfTopBound(Flat.c(fm(bs2, u2)), senv, ke, m, q, cm_cost)) ->
  SelfTopBound(Flat.c(Fa.Flat.more(s, fh, z => fm(bs, u),
    z => Fa.Flat.or(fh(Unit{}), fm, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}))), senv, ke, m, r,
    By.More.cost(k, 5n, ch_cost, cm_cost)):
  self.top.more.go(k, s, sym.classify(k, s, hm_sym), bs, u, fh, fm, senv, ke, m, r, ch_cost, cm_cost, hs, hh, hm)

# Case Arm.gen top bound (4 cases on Nt.Special.of(j) and Sl.Tree.of(j, nr))
# --------------------------------------------------------------------------

def arm.gen.node.c(s: Sl.Fields, +nr: Nat, +j: List<&2, Word(8n)>, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code) ->
  {Gen.c(Sl.Arm.gen(s, Sl.Tree.node{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))) ==
   Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), Gen.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m))}} : Nt.Ins}:
  match s:
    case Sl.Fields.load{}:
      gen.with.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m), 0n, c => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), c}})
    case Sl.Fields.let{}:
      gen.with.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m), 0n, c => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), c}})

def arm.gen.leaf.c(s: Sl.Fields, +nr: Nat, +j: List<&2, Word(8n)>, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code) ->
  {Gen.c(Sl.Arm.gen(s, Sl.Tree.leaf{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))) ==
   Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], Gen.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m))} : Nt.Ins}:
  match s:
    case Sl.Fields.load{}:
      gen.with.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], c})
    case Sl.Fields.let{}:
      gen.with.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], c})

def self.top.arm.gen.let(+nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +ch_cost: Nat,
  +hs1: {ExpsSimple(Env.es(senv1)) == True{} : Bool},
  +hn1: {Env.n(senv1) == 1n+n : Nat},
  hh: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    SelfTopBound(c1, se2, ke, m2, q, ch_cost),
  +q: Cd.Out) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), 1n+m, q))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Lets.cost(nr, 5n), ch_cost)), 64n)), Nat.mul(16n, Out.top(q)))):
  +T = Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Lets.cost(nr, 5n), ch_cost)), 64n))
  +R = Nat.max(T, Nat.mul(16n, Out.top(q)))
  +se2 = Sl.Env.with(Sl.Exp.locs(nr, 1n+m, Nil{}), senv1)
  +hs2 = env.with.simple(Sl.Exp.locs(nr, 1n+m, Nil{}), senv1, exp.locs.simple(nr, 1n+m, Nil{}, {==}), hs1)
  +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
    Equal.trans(Nat, Env.n(se2), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), Env.n(senv1)), Nat.add(nr, 1n+n),
      env.with.n(Sl.Exp.locs(nr, 1n+m, Nil{}), senv1),
      (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), Nat.add(nr, 0n), exp.locs.len(nr, 1n+m, Nil{})) : {Nat.add(_, Env.n(senv1)) == Nat.add(nr, 1n+n) : Nat};
       %Equal.sym(Nat, Nat.add(nr, 0n), nr, K.add.zero(nr)) : {Nat.add(_, Env.n(senv1)) == Nat.add(nr, 1n+n) : Nat};
       Equal.cong(Nat, Nat, z => Nat.add(nr, z), Env.n(senv1), 1n+n, hn1)))
  +m2 = Nat.add(nr, 1n+m)
  +sub_ins = Gen.c(Sl.Code.gen(c1, se2, ke, m2))
  +sub = Cd.Ins.code(sub_ins, m2, q)
  +o1 = Cd.Ins.code(Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins), 1n+m, q)
  +ho1 = ins.fields.top(nr, j, m, 0n, sub_ins, 1n+m, q)
  +hlc = lets.cost.r5(nr)
  %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
    Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins),
    gen.with.c(Sl.Code.gen(c1, se2, ke, m2), 0n, c => Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, c))) :
    Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, 1n+m, q))), R)
  K.le.trans(Nat.mul(16n, Out.top(o1)), Nat.mul(16n, Nat.max(m2, Out.top(sub))), R,
    Li.le([Out.top(o1), Nat.max(m2, Out.top(sub))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (ho1, {==})),
    mul16.max.le(m2, Out.top(sub), R,
      K.le.trans(Nat.mul(16n, m2), T, R,
        Li.le([m, nr, By.Lets.cost(nr, 5n), ch_cost], [Li.F{Li.M{16n, Li.V{1n}}, Li.V{2n}}], Li.M{16n, Li.P{Li.V{1n}, Li.P{Li.C{1n}, Li.V{0n}}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.C{64n}}}, (hlc, {==})),
        As.max.l(T, Nat.mul(16n, Out.top(q)))),
      K.le.trans(Nat.mul(16n, Out.top(sub)), Nat.max(Nat.add(Nat.mul(16n, m2), Nat.add(ch_cost, 64n)), Nat.mul(16n, Out.top(q))), R,
        hh(se2, m2, q, hs2, hn2),
        max.mono(Nat.add(Nat.mul(16n, m2), Nat.add(ch_cost, 64n)), T, Nat.mul(16n, Out.top(q)), Nat.mul(16n, Out.top(q)),
          Li.le([m, nr, By.Lets.cost(nr, 5n), ch_cost], [Li.F{Li.M{16n, Li.V{1n}}, Li.V{2n}}], Li.P{Li.M{16n, Li.P{Li.V{1n}, Li.P{Li.C{1n}, Li.V{0n}}}}, Li.P{Li.V{3n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.C{64n}}}, (hlc, {==})),
          K.le.refl(Nat.mul(16n, Out.top(q)))))))

def self.top.arm.gen(t: Sl.Tree, sp: Nt.Special, +nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +ch_cost: Nat,
  esp: {Nt.Special.of(j) == sp : Nt.Special},
  et: {Sl.Tree.of(j, nr) == t : Sl.Tree},
  +hs1: {ExpsSimple(Env.es(senv1)) == True{} : Bool},
  +hn1: {Env.n(senv1) == 1n+n : Nat},
  +hlt: {Nat.is_lt(nr, 16n) == True{} : Bool},
  hh: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    SelfTopBound(c1, se2, ke, m2, q, ch_cost),
  +q: Cd.Out) ->
  Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Arm.gen(Sl.Fields.of(sp), t, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), 1n+m, q))),
    Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Fields.cost(sp, nr, 5n), ch_cost)), 64n)), Nat.mul(16n, Out.top(q)))):
  match t sp et:
    case Sl.Tree.node{} +sp0 et0:
      +T = Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Fields.cost(sp0, nr, 5n), ch_cost)), 64n))
      +R = Nat.max(T, Nat.mul(16n, Out.top(q)))
      +enr = K.p2.fst({nr == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j))), tree.of.node(j, nr, et0))
      +se2 = Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1)
      +hs2 = env.with.simple([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1, {==}, hs1)
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 2n, enr) : {Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Env.n(se2), 2n+Env.n(senv1), 2n+(1n+n), env.with.n([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1),
           Equal.cong(Nat, Nat, z => 2n+z, Env.n(senv1), 1n+n, hn1)))
      +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, 3n+m)), 3n+m, q)
      +o2 = Cd.Exp.put(Sl.Exp.half(m, False{}), 2n+m, 2n+m, sub)
      +o1 = Cd.Exp.put(Sl.Exp.half(m, True{}), 1n+m, 1n+m, o2)
      +ho2 : Le(Out.top(o2), Nat.max(3n+m, Out.top(sub))) = exp.half.put.top(m, False{}, 2n+m, sub)
      +ho1 : Le(Out.top(o1), Nat.max(3n+m, Out.top(sub))) =
        K.le.trans(Out.top(o1), Nat.max(2n+m, Out.top(o2)), Nat.max(3n+m, Out.top(sub)), exp.half.put.top(m, True{}, 1n+m, o2),
          As.max.le(2n+m, Out.top(o2), Nat.max(3n+m, Out.top(sub)),
            K.le.trans(2n+m, 3n+m, Nat.max(3n+m, Out.top(sub)), K.le.succ(2n+m, 2n+m, K.le.refl(2n+m)), As.max.l(3n+m, Out.top(sub))), ho2))
      %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.of(sp0), Sl.Tree.node{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), Gen.c(Sl.Code.gen(c1, se2, ke, 3n+m))}},
        arm.gen.node.c(Sl.Fields.of(sp0), nr, j, m, senv1, ke, c1)) :
        Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, 1n+m, q))), R)
      K.le.trans(Nat.mul(16n, Out.top(o1)), Nat.mul(16n, Nat.max(3n+m, Out.top(sub))), R,
        Li.le([Out.top(o1), Nat.max(3n+m, Out.top(sub))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (ho1, {==})),
        mul16.max.le(3n+m, Out.top(sub), R,
          K.le.trans(Nat.mul(16n, 3n+m), T, R,
            Li.le([m, By.Fields.cost(sp0, nr, 5n), ch_cost], Nil{}, Li.M{16n, Li.P{Li.C{3n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{64n}}}, {==}),
            As.max.l(T, Nat.mul(16n, Out.top(q)))),
          K.le.trans(Nat.mul(16n, Out.top(sub)), Nat.max(Nat.add(Nat.mul(16n, 3n+m), Nat.add(ch_cost, 64n)), Nat.mul(16n, Out.top(q))), R,
            hh(se2, 3n+m, q, hs2, hn2),
            max.mono(Nat.add(Nat.mul(16n, 3n+m), Nat.add(ch_cost, 64n)), T, Nat.mul(16n, Out.top(q)), Nat.mul(16n, Out.top(q)),
              Li.le([m, By.Fields.cost(sp0, nr, 5n), ch_cost], Nil{}, Li.P{Li.M{16n, Li.P{Li.C{3n}, Li.V{0n}}}, Li.P{Li.V{2n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{64n}}}, {==}),
              K.le.refl(Nat.mul(16n, Out.top(q)))))))
    case Sl.Tree.leaf{} +sp0 et0:
      +T = Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Fields.cost(sp0, nr, 5n), ch_cost)), 64n))
      +R = Nat.max(T, Nat.mul(16n, Out.top(q)))
      +enr = K.p2.fst({nr == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j))), tree.of.leaf(j, nr, et0))
      +se2 = Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m})
      +hs2 = env.snoc.simple(senv1, Nt.Exp.loc{1n+m}, hs1, {==})
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 1n, enr) : {Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv1), 1n+(1n+n), env.snoc.n(senv1, Nt.Exp.loc{1n+m}),
           Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv1), 1n+n, hn1)))
      +sub_ins = Gen.c(Sl.Code.gen(c1, se2, ke, 2n+m))
      +sub = Cd.Ins.code(sub_ins, 2n+m, q)
      +o1 = Cd.Ins.code(Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], sub_ins}, 1n+m, q)
      +ho1 = ins.fix1.top(Nt.Test.ptr{}, Nt.Exp.loc{m}, Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), sub_ins, 1n+m, q, {==}, {==})
      %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.of(sp0), Sl.Tree.leaf{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], sub_ins},
        arm.gen.leaf.c(Sl.Fields.of(sp0), nr, j, m, senv1, ke, c1)) :
        Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, 1n+m, q))), R)
      K.le.trans(Nat.mul(16n, Out.top(o1)), Nat.mul(16n, Nat.max(2n+m, Out.top(sub))), R,
        Li.le([Out.top(o1), Nat.max(2n+m, Out.top(sub))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (ho1, {==})),
        mul16.max.le(2n+m, Out.top(sub), R,
          K.le.trans(Nat.mul(16n, 2n+m), T, R,
            Li.le([m, By.Fields.cost(sp0, nr, 5n), ch_cost], Nil{}, Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{64n}}}, {==}),
            As.max.l(T, Nat.mul(16n, Out.top(q)))),
          K.le.trans(Nat.mul(16n, Out.top(sub)), Nat.max(Nat.add(Nat.mul(16n, 2n+m), Nat.add(ch_cost, 64n)), Nat.mul(16n, Out.top(q))), R,
            hh(se2, 2n+m, q, hs2, hn2),
            max.mono(Nat.add(Nat.mul(16n, 2n+m), Nat.add(ch_cost, 64n)), T, Nat.mul(16n, Out.top(q)), Nat.mul(16n, Out.top(q)),
              Li.le([m, By.Fields.cost(sp0, nr, 5n), ch_cost], Nil{}, Li.P{Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.V{2n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{64n}}}, {==}),
              K.le.refl(Nat.mul(16n, Out.top(q)))))))
    case Sl.Tree.none{} Nt.Special.none{} _:
      +T = Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(0n, ch_cost)), 64n))
      +R = Nat.max(T, Nat.mul(16n, Out.top(q)))
      +se2 = Sl.Env.with(Sl.Exp.loads(nr, m, 0n), senv1)
      +hs2 = env.with.simple(Sl.Exp.loads(nr, m, 0n), senv1,
        exp.loads.simple(nr, m, 0n, Li.le([nr], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.C{1000n}, (K.lt.le(nr, 16n, hlt), {==}))), hs1)
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Env.n(se2), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(nr, m, 0n)), Env.n(senv1)), Nat.add(nr, 1n+n),
          env.with.n(Sl.Exp.loads(nr, m, 0n), senv1),
          (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Exp.loads(nr, m, 0n)), nr, exp.loads.len(nr, m, 0n)) : {Nat.add(_, Env.n(senv1)) == Nat.add(nr, 1n+n) : Nat};
           Equal.cong(Nat, Nat, z => Nat.add(nr, z), Env.n(senv1), 1n+n, hn1)))
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, 1n+m)), 1n+m, q))),
        Nat.max(Nat.add(Nat.mul(16n, 1n+m), Nat.add(ch_cost, 64n)), Nat.mul(16n, Out.top(q))), R,
        hh(se2, 1n+m, q, hs2, hn2),
        max.mono(Nat.add(Nat.mul(16n, 1n+m), Nat.add(ch_cost, 64n)), T, Nat.mul(16n, Out.top(q)), Nat.mul(16n, Out.top(q)),
          Li.le([m, ch_cost], Nil{}, Li.P{Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.C{0n}, Li.V{1n}}}, Li.C{64n}}}, {==}),
          K.le.refl(Nat.mul(16n, Out.top(q)))))
    case Sl.Tree.none{} Nt.Special.zero{} _:
      self.top.arm.gen.let(nr, j, n, m, senv1, ke, c1, ch_cost, hs1, hn1, hh, q)
    case Sl.Tree.none{} Nt.Special.succ{} _:
      self.top.arm.gen.let(nr, j, n, m, senv1, ke, c1, ch_cost, hs1, hn1, hh, q)
    case Sl.Tree.none{} Nt.Special.wnil{} _:
      self.top.arm.gen.let(nr, j, n, m, senv1, ke, c1, ch_cost, hs1, hn1, hh, q)
    case Sl.Tree.none{} Nt.Special.wcon{} _:
      self.top.arm.gen.let(nr, j, n, m, senv1, ke, c1, ch_cost, hs1, hn1, hh, q)
    case Sl.Tree.none{} Nt.Special.u32{} _:
      self.top.arm.gen.let(nr, j, n, m, senv1, ke, c1, ch_cost, hs1, hn1, hh, q)

def code.is_ret.slim(c: Cd0.Code, h: By.Ok(By.Code.is_ret(c))) -> By.Slim(c):
  match c h:
    case Cd0.Code.ret{_} _:
      {==}
    case Cd0.Code.stuck{} e:
      K.ft(By.Slim(Cd0.Code.stuck{}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.lit{+a} e:
      K.ft(By.Slim(Cd0.Code.lit{a}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.eval{+a} e:
      K.ft(By.Slim(Cd0.Code.eval{a}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.app{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.app{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.apply{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.apply{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.call{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.call{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.jump{+a} e:
      K.ft(By.Slim(Cd0.Code.jump{a}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.min{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.min{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.push{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.push{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.clo{+a, +b, +d, +g} e:
      K.ft(By.Slim(Cd0.Code.clo{a, b, d, g}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.exp{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.exp{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.pap{+a, +b, +d, +g} e:
      K.ft(By.Slim(Cd0.Code.pap{a, b, d, g}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.tup{+a, +b, +d, +g} e:
      K.ft(By.Slim(Cd0.Code.tup{a, b, d, g}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.con{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.con{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.open{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.open{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.split{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.split{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.unpair{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.unpair{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.data{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.data{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.rfl{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.rfl{a, b}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.mat{+a, +b, +d, +g} e:
      K.ft(By.Slim(Cd0.Code.mat{a, b, d, g}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.more{+a, +b, +d} e:
      K.ft(By.Slim(Cd0.Code.more{a, b, d}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.case{+a, +b, +d, +g, +h0} e:
      K.ft(By.Slim(Cd0.Code.case{a, b, d, g, h0}), Equal.sym(Bool, False{}, True{}, e))
    case Cd0.Code.cut{+a, +b} e:
      K.ft(By.Slim(Cd0.Code.cut{a, b}), Equal.sym(Bool, False{}, True{}, e))

def caps.ok.len(+as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  he: CapsOk(as, fenv, kn, i, last, klast)) ->
  {List.length(&2, Fl.Atom, Caps.as(Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last))) == By.Caps.count(By.Atoms.know(as, kn)) : Nat}:
  (hlen, _) = he
  hlen

def code.self_top(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hslim: By.Slim(c), +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hn: {Env.n(senv) == n : Nat}, +he: EnvMatch(fenv, kn), +hk: Le(2n, k)) ->
  SelfTopBound(Flat.c(Fa.Code.flat(c, o, fenv, n, bs, u)), senv, ke, m, r, By.Code.cost(c, 5n, 5n, kn, k, late)):
  match c hslim:
    case Cd0.Code.stuck{} _:
      self.top.stuck(senv, ke, m, r, By.Code.cost(Cd0.Code.stuck{}, 5n, 5n, kn, k, late))
    case Cd0.Code.ret{+a} _:
      self.top.leaf(Fl.Code.ret{Fa.Atom.flat(fenv, a)}, senv, ke, m, r, 2n, By.Code.cost(Cd0.Code.ret{a}, 5n, 5n, kn, k, late),
        ins.give.top(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), ke, m, r, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), hke),
        Li.le([By.Code.cost(Cd0.Code.ret{a}, 5n, 5n, kn, k, late)], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.lit{+v} _:
      +cost = By.Code.cost(Cd0.Code.lit{v}, 5n, 5n, kn, k, late)
      +h = lit.code.top(v, n, senv, ke, m, r, 32n, hs, LitCont.ret{},
        +a => _ => +se2 => +m2 => +hs2 =>
          +M = Nat.max(Nat.add(Nat.mul(16n, m2), 32n), Nat.mul(16n, Out.top(r)))
          +hg = ins.give.top(Sl.Atom.exp(se2, a), ke, m2, r, atom.simple(se2, a, hs2), hke)
          K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Sl.Ins.give(Sl.Atom.exp(se2, a), ke), m2, r))),
            Nat.mul(16n, Nat.max(2n+m2, Out.top(r))), M,
            Li.le([Out.top(Cd.Ins.code(Sl.Ins.give(Sl.Atom.exp(se2, a), ke), m2, r)), Nat.max(2n+m2, Out.top(r))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (hg, {==})),
            mul16.max.le(2n+m2, Out.top(r), M,
              K.le.trans(Nat.mul(16n, 2n+m2), Nat.add(Nat.mul(16n, m2), 32n), M,
                Li.le([m2], Nil{}, Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.C{32n}}, {==}),
                As.max.l(Nat.add(Nat.mul(16n, m2), 32n), Nat.mul(16n, Out.top(r)))),
              As.max.r(Nat.add(Nat.mul(16n, m2), 32n), Nat.mul(16n, Out.top(r))))))
      K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a => _ => Fl.Code.ret{a}), senv, ke, m)), m, r))),
        Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(v, 5n, 5n), 32n)), Nat.mul(16n, Out.top(r))),
        Nat.max(Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)), Nat.mul(16n, Out.top(r))), h,
        max.mono(Nat.add(Nat.mul(16n, m), Nat.add(By.Lit.cost(v, 5n, 5n), 32n)), Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n)),
          Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
          Li.le([m, k, By.Lit.cost(v, 5n, 5n)], Nil{}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{32n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{31n}, Li.P{Li.M{2n, Li.V{1n}}, Li.V{2n}}}, Li.C{64n}}}, {==}),
          K.le.refl(Nat.mul(16n, Out.top(r)))))
    case Cd0.Code.eval{+a} _:
      self.top.leaf(Fl.Code.eval{Fa.Atom.flat(fenv, a)}, senv, ke, m, r, 2n, By.Code.cost(Cd0.Code.eval{a}, 5n, 5n, kn, k, late),
        ins.eval.top(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), ke, m, r, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), hke),
        Li.le([By.Code.cost(Cd0.Code.eval{a}, 5n, 5n, kn, k, late)], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.app{+q, +f, +x} _:
      self.top.leaf(Fl.Code.app{q, Fa.Atom.flat(fenv, f), Fa.Atom.flat(fenv, x)}, senv, ke, m, r, 2n, By.Code.cost(Cd0.Code.app{q, f, x}, 5n, 5n, kn, k, late),
        ins.app.top(q, Sl.Atom.exp(senv, Fa.Atom.flat(fenv, f)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, x)), ke, m, r,
          atom.simple(senv, Fa.Atom.flat(fenv, f), hs), atom.simple(senv, Fa.Atom.flat(fenv, x), hs), hke),
        Li.le([By.Code.cost(Cd0.Code.app{q, f, x}, 5n, 5n, kn, k, late)], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.apply{+t, +f, +p} _:
      +es = {[Sl.Atom.exp(senv, Fa.Atom.flat(fenv, f)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p)), ke] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, f))), Simple(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p))) && (Simple(ke) && True{}),
        atom.simple(senv, Fa.Atom.flat(fenv, f), hs),
        K.and.i(Simple(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p))), Simple(ke) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, p), hs), K.and.i(Simple(ke), True{}, hke, {==})))
      self.top.leaf(Fl.Code.apply{t, Fa.Atom.flat(fenv, f), Fa.Atom.flat(fenv, p)}, senv, ke, m, r, 2n, By.Code.cost(Cd0.Code.apply{t, f, p}, 5n, 5n, kn, k, late),
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, m, r, hes),
        Li.le([By.Code.cost(Cd0.Code.apply{t, f, p}, 5n, 5n, kn, k, late)], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.call{+j, +as} _:
      +xs = Fa.Atoms.flat(fenv, as)
      +hag = args.cost.ge(as, fenv, kn, 5n, {==}, he)
      +hc : Le(Nat.mul(16n, List.length(&2, Fl.Atom, xs)), By.Code.cost(Cd0.Code.call{j, as}, 5n, 5n, kn, k, late)) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, xs), List.length(&2, Cd0.Atom, as), atoms.flat.len(fenv, as)) : Le(Nat.mul(16n, _), By.Code.cost(Cd0.Code.call{j, as}, 5n, 5n, kn, k, late));
         Li.le([List.length(&2, Cd0.Atom, as), By.Args.cost(as, kn, 5n), By.Late(late, 5n, 5n), k], [Li.F{Li.M{24n, Li.V{0n}}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.C{13n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{1n}}}}, (hag, {==})))
      self.top.call(Fa.Atoms.fit(Fa.Place.args(o, j), xs), j, xs, n, senv, ke, m, r, By.Code.cost(Cd0.Code.call{j, as}, 5n, 5n, kn, k, late), hs, hke, hc)
    case Cd0.Code.jump{+j} _:
      self.top.leaf(Fl.Code.jump{Nt.Fn.call(j), Nil{}}, senv, ke, m, r, 2n, By.Code.cost(Cd0.Code.jump{j}, 5n, 5n, kn, k, late),
        jump.put.top([ke], Cd.Word32.fn{Nt.Fn.call(j)}, 0n, m, r, K.and.i(Simple(ke), True{}, hke, {==})),
        Li.le([By.Code.cost(Cd0.Code.jump{j}, 5n, 5n, kn, k, late)], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.min{+a, +b} _:
      +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +eb = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
      +hab = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
      +d : Nt.Ins = Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke)}
      +hd : Le(Out.top(Cd.Ins.code(d, 1n+m, r)), Nat.max(3n+m, Out.top(r))) =
        K.le.trans(Out.top(Cd.Ins.code(d, 1n+m, r)), Nat.max(Nat.max(2n+m, Nat.max(0n, 3n+m)), Out.top(r)), Nat.max(3n+m, Out.top(r)),
          ins.if.simple.top(Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke), 1n+m, r, 0n, 3n+m, {==}, {==},
            +q => (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, q)), Out.top(q), ins.stuck.top(1n+m, q)) : Le(_, Nat.max(0n, Out.top(q))); As.max.r(0n, Out.top(q))),
            ins.give.top(Nt.Exp.loc{m}, ke, 1n+m, r, {==}, hke)),
          max.mono(Nat.max(2n+m, Nat.max(0n, 3n+m)), 3n+m, Out.top(r), Out.top(r),
            As.max.le(2n+m, Nat.max(0n, 3n+m), 3n+m, K.le.succ(2n+m, 2n+m, K.le.refl(2n+m)), As.max.le(0n, 3n+m, 3n+m, K.le.of_zero(3n+m), K.le.refl(3n+m))), K.le.refl(Out.top(r))))
      +ho : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, ke, m)), m, r)), Nat.max(3n+m, Out.top(r))) =
        K.le.trans(Out.top(Cd.Call.put([ea, eb], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, Cd.Ins.code(d, 1n+m, r))),
          Nat.max(Nat.max(1n+m, 1n+m), Out.top(Cd.Ins.code(d, 1n+m, r))), Nat.max(3n+m, Out.top(r)),
          call.put.top([ea, eb], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, Cd.Ins.code(d, 1n+m, r), hab),
          As.max.le(Nat.max(1n+m, 1n+m), Out.top(Cd.Ins.code(d, 1n+m, r)), Nat.max(3n+m, Out.top(r)),
            K.le.trans(Nat.max(1n+m, 1n+m), 3n+m, Nat.max(3n+m, Out.top(r)),
              As.max.le(1n+m, 1n+m, 3n+m, Li.le([m], Nil{}, Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{3n}, Li.V{0n}}, {==}), Li.le([m], Nil{}, Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{3n}, Li.V{0n}}, {==})), As.max.l(3n+m, Out.top(r))), hd))
      self.top.leaf(Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, ke, m, r, 3n, By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kn, k, late),
        ho, Li.le([By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kn, k, late)], Nil{}, Li.C{48n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}))
    case Cd0.Code.push{+f, +as, +d} Tuple{Tuple{hone, _}, Tuple{_, hd_slim}}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +bf = By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{}))
      +ecnt = caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{})))
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), By.Caps.count(xs), ecnt) : Le(_, 1n);
         K.le.trans(By.Caps.count(xs), List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +csub = By.Code.cost(d, 5n, 5n, kn, 6n, True{})
      +cost = By.Code.cost(Cd0.Code.push{f, as, d}, 5n, 5n, kn, k, late)
      self.top.push(cp, o,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => Fa.Code.flat(d, o, fenv, n, bs2, u2),
        senv, ke, m, r, csub, cost, hs, hke, hle1,
        +bs2 => +u2 => code.self_top(d, o, fenv, n, bs2, u2, senv, Nt.Exp.loc{m}, 1n+m, r, kn, 6n, True{}, hd_slim, hs, {==}, hn, he, {==}),
        Li.le([k, By.Caps.cost(xs, 5n, 5n), bf, csub], Nil{}, Li.P{Li.C{16n}, Li.V{3n}}, Li.P{Li.C{57n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}))
    case Cd0.Code.clo{+q, +f, +as, +d} Tuple{Tuple{hone, hd_ret}, _}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +bf = By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +ecnt = caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{})))
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +c0 = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.loc(5n)]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(43n, By.Caps.cost(xs, 5n, 5n)), Nat.add(bf, c1))
      %hold.cost.eq(cnt, xs, bf, kw => lt => By.Code.cost(d, 5n, 5n, By.Env.with(kn, [kw]), k, lt), late) :
        SelfTopBound(Flat.c(Fa.Code.flat(Cd0.Code.clo{q, f, as, d}, o, fenv, n, bs, u)), senv, ke, m, r, _)
      self.top.clo(cp, o, q, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, cnt, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => +bs2 => +u2 => code.self_top(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          code.is_ret.slim(d, hd_ret),
          hs, hke, hn, env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.self_top(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(5n)]), k, True{},
          code.is_ret.slim(d, hd_ret),
          env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke, Equal.trans(Nat, Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
          env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk),
        Li.le([bf, c0], Nil{}, Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([By.Caps.cost(xs, 5n, 5n), bf, c1], Nil{}, Li.P{Li.C{16n}, Li.V{2n}}, Li.P{Li.P{Li.C{43n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}))
    case Cd0.Code.exp{+f, +as, +d} Tuple{Tuple{hone, hd_ret}, _}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 0n, Nil{})
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +bf = By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +ecnt = caps.ok.len(as, fenv, kn, 0n, Nil{}, Nil{}, caps.ok(as, fenv, kn, 0n, Nil{}, Nil{}, he, Unit{}))
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +c0 = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.loc(5n)]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(43n, By.Caps.cost(xs, 5n, 5n)), Nat.add(bf, c1))
      %hold.cost.eq(cnt, xs, bf, kw => lt => By.Code.cost(d, 5n, 5n, By.Env.with(kn, [kw]), k, lt), late) :
        SelfTopBound(Flat.c(Fa.Code.flat(Cd0.Code.exp{f, as, d}, o, fenv, n, bs, u)), senv, ke, m, r, _)
      self.top.exp(cp, o, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, cnt, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => +bs2 => +u2 => code.self_top(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          code.is_ret.slim(d, hd_ret),
          hs, hke, hn, env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.self_top(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(5n)]), k, True{},
          code.is_ret.slim(d, hd_ret),
          env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke, Equal.trans(Nat, Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
          env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk),
        Li.le([bf, c0], Nil{}, Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([By.Caps.cost(xs, 5n, 5n), bf, c1], Nil{}, Li.P{Li.C{16n}, Li.V{2n}}, Li.P{Li.P{Li.C{43n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}))
    case Cd0.Code.pap{+j, +q, +a, +d} hd_ret:
      +csub = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.loc(5n)]), k, True{})
      +cost = By.Code.cost(Cd0.Code.pap{j, q, a, d}, 5n, 5n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      flat.with.top(Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c3}, senv, ke, m, r, cost,
        +c0 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +es = {[Nt.Exp.imm{Nt.Wd.hdr{2n, Fa.Fn.pap(j, q)}}, ea] : List<&2, Nt.Exp>}
          +hes = K.and.i(True{}, Simple(ea) && True{}, {==}, K.and.i(Simple(ea), True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hsub : SelfTopBound(c0, se2, ke, 1n+m, r, csub) =
            (%ec0 : SelfTopBound(_, se2, ke, 1n+m, r, csub);
             code.self_top(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(5n)]), k, True{},
               code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
               Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
               env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk))
          +hcel : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.fun{}, es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}), c => Sl.Op.ins(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, senv, m, c))) :
              Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub)));
             K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.fun{}, es, m, sub)),
               Nat.max(Nat.max(1n+m, 2n+m), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
               cell.put.top(Nt.Cell.fun{}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, 2n+m), 2n+m, Out.top(sub), Out.top(sub),
                 As.max.le(1n+m, 2n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.refl(2n+m)), K.le.refl(Out.top(sub)))))
          self.top.step(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m, r, 2n, 1n, Out.top(sub), csub, cost,
            hcel, hsub,
            Li.le([cost], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}),
            Li.le([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{1n}}, Li.P{Li.C{57n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==})))
    case Cd0.Code.tup{+q, +a, +b, +d} hd_ret:
      +csub = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.loc(5n)]), k, True{})
      +cost = By.Code.cost(Cd0.Code.tup{q, a, b, d}, 5n, 5n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      flat.with.top(Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c3}, senv, ke, m, r, cost,
        +c0 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +eb = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hsub : SelfTopBound(c0, se2, ke, 1n+m, r, csub) =
            (%ec0 : SelfTopBound(_, se2, ke, 1n+m, r, csub);
             code.self_top(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(5n)]), k, True{},
               code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
               Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
               env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk))
          +hcel : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.pair{q}, es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}), c => Sl.Op.ins(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, m, c))) :
              Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub)));
             K.le.trans(Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m, sub)),
               Nat.max(Nat.max(1n+m, 2n+m), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
               cell.put.top(Nt.Cell.pair{q}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, 2n+m), 2n+m, Out.top(sub), Out.top(sub),
                 As.max.le(1n+m, 2n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.refl(2n+m)), K.le.refl(Out.top(sub)))))
          self.top.step(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m, r, 2n, 1n, Out.top(sub), csub, cost,
            hcel, hsub,
            Li.le([cost], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}),
            Li.le([By.Atom.price(a, kn, 5n), By.Atom.price(b, kn, 5n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{2n}}, Li.P{Li.C{87n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})))
    case Cd0.Code.con{+a, +b, +d} hd_slim:
      +sx = Fa.Env.sym(fenv, a)
      +sy = Fa.Env.sym(fenv, b)
      +kn2 = By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}])
      +csub = By.Code.cost(d, 5n, 5n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.con{a, b, d}, 5n, 5n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      flat.with.top(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c3}, senv, ke, m, r, cost,
        +c0 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Sym.at(sx))
          +eb = Sl.Atom.exp(senv, Fa.Sym.at(sy))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Sym.at(sx), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Sym.at(sy), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hcall : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)),
               Nt.Ins.call{Sl.Rt.cons(), es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}), c => Sl.Op.ins(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, senv, m, c))) :
              Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub)));
             K.le.trans(Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub)),
               Nat.max(Nat.max(1n+m, 1n+m), Out.top(sub)), Nat.max(2n+m, Out.top(sub)),
               call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub, hes),
               max.mono(Nat.max(1n+m, 1n+m), 2n+m, Out.top(sub), Out.top(sub),
                 As.max.le(1n+m, 1n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))), K.le.refl(Out.top(sub)))))
          +hsub : SelfTopBound(c0, se2, ke, 1n+m, r, csub) =
            (%ec0 : SelfTopBound(_, se2, ke, 1n+m, r, csub);
             code.self_top(d, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u, se2, ke, 1n+m, r, kn2, k, False{},
               hd_slim, env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
               Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
               env.match.push(fenv, kn, By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}, Fa.Sym.list{n, sx, sy}, he, (env.sym.match(fenv, kn, a, he), env.sym.match(fenv, kn, b, he))), hk))
          self.top.step(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m, r, 2n, 1n, Out.top(sub), csub, cost,
            hcall, hsub,
            Li.le([cost], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}),
            Li.le([By.Late(late, 5n, 5n), By.Atom.price(a, kn, 5n), By.Atom.price(b, kn, 5n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{3n}}, Li.P{Li.C{16n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==})))
    case Cd0.Code.open{+a, +d} hd_slim:
      +csub = By.Code.cost(d, 5n, 5n, By.Env.with(kn, [By.Know.loc(5n), By.Know.loc(5n)]), k, False{})
      +oc = By.Code.cost(Cd0.Code.open{a, d}, 5n, 5n, kn, k, late)
      self.top.open(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), n, late,
        x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u),
        x => y => l => By.Code.cost(d, 5n, 5n, By.Env.with(kn, [x, y]), k, l),
        csub, oc, {==}, {==},
        senv, ke, m, r, hs, env.sym.match(fenv, kn, a, he),
        +k1 => +k2 => +s1 => +s2 => h1 => h2 =>
          +he2 : EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), By.Env.with(kn, [k1, k2])) =
            (%K.app.assoc(By.Know, kn, [k1], [k2]) : EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), _);
             env.match.push(Fa.Env.push(fenv, s1), By.Env.with(kn, [k1]), k2, s2, env.match.push(fenv, kn, k1, s1, he, h1), h2))
          code.self_top(d, o, Fa.Env.push(Fa.Env.push(fenv, s1), s2), n, bs, u, senv, ke, m, r, By.Env.with(kn, [k1, k2]), k, late, hd_slim, hs, hke, hn, he2, hk),
        (%K.app.assoc(By.Know, kn, [By.Know.loc(5n)], [By.Know.loc(5n)]) :
          SelfTopBound(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u)), Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, By.Code.cost(d, 5n, 5n, _, k, False{}));
         code.self_top(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u,
           Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, By.Env.with(By.Env.with(kn, [By.Know.loc(5n)]), [By.Know.loc(5n)]), k, False{},
           hd_slim, env.with.simple(Sl.Exp.locs(2n, m, Nil{}), senv, {==}, hs), hke,
           Equal.trans(Nat, Env.n(Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)), 2n+Env.n(senv), 2n+n, env.with.n(Sl.Exp.locs(2n, m, Nil{}), senv), Equal.cong(Nat, Nat, z => 2n+z, Env.n(senv), n, hn)),
           env.match.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(5n)]), By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{1n+n}},
             env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), {==}), hk)))
    case Cd0.Code.split{+q, +a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.load(5n), By.Know.load(5n)])
      +csub = By.Code.cost(d, 5n, 5n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.split{q, a, d}, 5n, 5n, kn, k, late)
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +hs2 = env.with.simple(Sl.Exp.loads(2n, m, 0n), senv, {==}, hs)
      +hn2 : {Env.n(se2) == 2n+n : Nat} =
        Equal.trans(Nat, Env.n(se2), 2n+Env.n(senv), 2n+n, env.with.n(Sl.Exp.loads(2n, m, 0n), senv), Equal.cong(Nat, Nat, z => 2n+z, Env.n(senv), n, hn))
      +he2 : EnvMatch(Fa.Env.levels(2n, n, fenv), kn2) = env.match.loads(2n, n, fenv, kn, 5n, {==}, he)
      self.top.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3)), senv, ke, m, r, cost,
        _ => _ => flat.with.top(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3), senv, ke, m, r, cost,
          +c0 => ec0 =>
            self.top.split.if(Fa.Code.needs_pair(c0, n, 8n), q, x, c0, senv, ke, m, r, csub, cost, hs,
              +q0 => (%ec0 : SelfTopBound(_, se2, ke, 1n+m, q0, csub); code.self_top(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u, se2, ke, 1n+m, q0, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)),
              Li.le([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{1n}}, Li.P{Li.C{71n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==}))))
    case Cd0.Code.unpair{+a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)])
      +csub = By.Code.cost(d, 5n, 5n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.unpair{a, d}, 5n, 5n, kn, k, late)
      +se2 = Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv)
      +hs2 = env.with.simple(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv, {==}, hs)
      +hn2 : {Env.n(se2) == 3n+n : Nat} =
        Equal.trans(Nat, Env.n(se2), 3n+Env.n(senv), 3n+n, env.with.n(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv), Equal.cong(Nat, Nat, z => 3n+z, Env.n(senv), n, hn))
      +he1 = env.match.push(fenv, kn, By.Know.loc(5n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==})
      +he2 : EnvMatch(Fa.Env.levels(3n, n, fenv), kn2) =
        (%K.app.assoc(By.Know, kn, [By.Know.loc(5n)], [By.Know.load(5n), By.Know.load(5n)]) : EnvMatch(Fa.Env.levels(2n, 1n+n, Fa.Env.level(fenv, n)), _);
         env.match.loads(2n, 1n+n, Fa.Env.level(fenv, n), By.Env.with(kn, [By.Know.loc(5n)]), 5n, {==}, he1))
      self.top.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}), senv, ke, m, r, cost,
        _ => _ => flat.with.top(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}, senv, ke, m, r, cost,
          +c0 => ec0 =>
            +ex = Sl.Atom.exp(senv, x)
            +hex = atom.simple(senv, x, hs)
            +sub_ins = Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))
            +sub = Cd.Ins.code(sub_ins, 2n+m, r)
            +d_ins : Nt.Ins = Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), sub_ins}
            +o_let = Cd.Ins.code(d_ins, 1n+m, r)
            +o_all = Cd.Ins.code(Sl.Ins.pair(ex, d_ins), m, r)
            +ho_all : Le(Out.top(o_all), Nat.max(2n+m, Out.top(sub))) =
              K.le.trans(Out.top(o_all), Nat.max(1n+m, Out.top(o_let)), Nat.max(2n+m, Out.top(sub)),
                ins.fix1.top(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), d_ins, m, r, hex, hex),
                As.max.le(1n+m, Out.top(o_let), Nat.max(2n+m, Out.top(sub)),
                  K.le.trans(1n+m, 2n+m, Nat.max(2n+m, Out.top(sub)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), As.max.l(2n+m, Out.top(sub))),
                  exp.flag.put.top(m, 1n+m, sub)))
            +hsub : SelfTopBound(c0, se2, ke, 2n+m, r, csub) =
              (%ec0 : SelfTopBound(_, se2, ke, 2n+m, r, csub); code.self_top(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u, se2, ke, 2n+m, r, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk))
            +ho_allg : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Out.top(sub))) =
              (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), Sl.Ins.pair(ex, d_ins),
                 gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), Fl.Split.room(), c => Sl.Ins.pair(ex, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), c}))) :
                Le(Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Out.top(sub))); ho_all)
            self.top.step(Fl.Code.unpair{x, c0}, senv, ke, m, r, 2n, 2n, Out.top(sub), csub, cost, ho_allg, hsub,
              Li.le([cost], Nil{}, Li.C{32n}, Li.P{Li.V{0n}, Li.C{64n}}, {==}),
              Li.le([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.P{Li.C{32n}, Li.V{1n}}, Li.P{Li.C{88n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==}))))
    case Cd0.Code.data{+a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, 5n, 5n, kn, k, late)
      +cost = By.Code.cost(Cd0.Code.data{a, d}, 5n, 5n, kn, k, late)
      +hle : Le(csub, cost) = Li.le([By.Late(late, 5n, 5n), By.Atom.price(a, kn, 5n), csub], Nil{}, Li.V{2n}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      self.top.test(x, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.data{x, c3}, senv, ke, m, r, csub, cost,
        code.self_top(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk),
        +c0 => ec0 =>
          +ex = Sl.Atom.exp(senv, x)
          +hex = atom.simple(senv, x, hs)
          +sub_ins = Gen.c(Sl.Code.gen(c0, senv, ke, m))
          +ta = Nat.add(Nat.mul(16n, m), Nat.add(csub, 64n))
          +T = Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.data{x, c0}, senv, ke, m)),
            Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()},
            gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), c, Sl.Ins.stuck()})) :
            Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(16n, Out.top(r))))
          K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r))),
            Nat.max(Nat.max(Nat.mul(16n, 1n+m), Nat.max(ta, 0n)), Nat.mul(16n, Out.top(r))),
            Nat.max(T, Nat.mul(16n, Out.top(r))),
            ins.if.simple.top16(Nt.Test.data{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), m, r, ta, 0n, hex, {==},
              +q => (%ec0 : SelfTopBound(_, senv, ke, m, q, csub); code.self_top(d, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hd_slim, hs, hke, hn, he, hk)),
              (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Out.top(r), ins.stuck.top(m, r)) : Le(Nat.mul(16n, _), Nat.max(0n, Nat.mul(16n, Out.top(r)))); As.max.r(0n, Nat.mul(16n, Out.top(r))))),
            max.mono(Nat.max(Nat.mul(16n, 1n+m), Nat.max(ta, 0n)), T, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
              As.max.le(Nat.mul(16n, 1n+m), Nat.max(ta, 0n), T,
                Li.le([m, cost], Nil{}, Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==}),
                As.max.le(ta, 0n, T, Li.le([m, csub, cost], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{64n}}}, (hle, {==})), K.le.of_zero(T))),
              K.le.refl(Nat.mul(16n, Out.top(r))))), hle)
    case Cd0.Code.rfl{+a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, 5n, 5n, kn, k, late)
      +cost = By.Code.cost(Cd0.Code.rfl{a, d}, 5n, 5n, kn, k, late)
      +hle : Le(csub, cost) = Li.le([By.Late(late, 5n, 5n), By.Atom.price(a, kn, 5n), csub], Nil{}, Li.V{2n}, Li.P{Li.C{14n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      self.top.test(x, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.rfl{x, c3}, senv, ke, m, r, csub, cost,
        code.self_top(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk),
        +c0 => ec0 =>
          +ex = Sl.Atom.exp(senv, x)
          +hex = atom.simple(senv, x, hs)
          +sub_ins = Gen.c(Sl.Code.gen(c0, senv, ke, m))
          +ta = Nat.add(Nat.mul(16n, m), Nat.add(csub, 64n))
          +T = Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.rfl{x, c0}, senv, ke, m)),
            Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()},
            gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), c, Sl.Ins.stuck()})) :
            Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(16n, Out.top(r))))
          K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r))),
            Nat.max(Nat.max(Nat.mul(16n, 1n+m), Nat.max(ta, 0n)), Nat.mul(16n, Out.top(r))),
            Nat.max(T, Nat.mul(16n, Out.top(r))),
            ins.if.simple.top16(Nt.Test.rfl{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), m, r, ta, 0n, hex, {==},
              +q => (%ec0 : SelfTopBound(_, senv, ke, m, q, csub); code.self_top(d, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hd_slim, hs, hke, hn, he, hk)),
              (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Out.top(r), ins.stuck.top(m, r)) : Le(Nat.mul(16n, _), Nat.max(0n, Nat.mul(16n, Out.top(r)))); As.max.r(0n, Nat.mul(16n, Out.top(r))))),
            max.mono(Nat.max(Nat.mul(16n, 1n+m), Nat.max(ta, 0n)), T, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
              As.max.le(Nat.mul(16n, 1n+m), Nat.max(ta, 0n), T,
                Li.le([m, cost], Nil{}, Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==}),
                As.max.le(ta, 0n, T, Li.le([m, csub, cost], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{2n}, Li.C{64n}}}, (hle, {==})), K.le.of_zero(T))),
              K.le.refl(Nat.mul(16n, Out.top(r))))), hle)
    case Cd0.Code.mat{+a, +j, +h, +m0} Tuple{hh_slim, hm_slim}:
      self.top.mat(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), j, bs, u, late,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, 5n, 5n, kn, k, late), By.Code.cost(m0, 5n, 5n, kn, k, late), hs, env.sym.match(fenv, kn, a, he),
        +q => code.self_top(h, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.self_top(m0, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.more{+a, +h, +m0} Tuple{hh_slim, hm_slim}:
      self.top.more(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), bs, u,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, 5n, 5n, kn, k, late), By.Code.cost(m0, 5n, 5n, kn, k, late), hs, env.sym.match(fenv, kn, a, he),
        +q => code.self_top(h, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.self_top(m0, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.case{+a, +j, +nr, +h, +m0} Tuple{hlt, Tuple{hh_slim, hm_slim}}:
      +x = Fa.Atom.flat(fenv, a)
      +knh = By.Env.with(kn, By.Loads.know(nr, 5n))
      +ch_cost = By.Code.cost(h, 5n, 5n, knh, k, False{})
      +cm_cost = By.Code.cost(m0, 5n, 5n, kn, k, False{})
      +cost = By.Code.cost(Cd0.Code.case{a, j, nr, h, m0}, 5n, 5n, kn, k, late)
      +se1 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hs1 = env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==})
      +hn1 : {Env.n(se1) == 1n+n : Nat} = Equal.trans(Nat, Env.n(se1), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn))
      +he_h = env.match.loads(nr, 1n+n, fenv, kn, 5n, {==}, he)
      self.top.apart(x, bs, u,
        z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
          bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
          ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}}),
        senv, ke, m, r, cost,
        _ => _ => flat.or.top(Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
          bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
          ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}}, senv, ke, m, r, cost,
          +bs2 => +u2 => +c1 => +c2 => ec1 => ec2 =>
            +ex = Sl.Atom.exp(senv, x)
            +hex = atom.simple(senv, x, hs)
            +eat : {Sl.Env.at(se1, n) == Nt.Exp.loc{m} : Nt.Exp} = env.snoc.at(senv, Nt.Exp.loc{m}, n, hn)
            +arm_ins = Gen.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m))
            +ch_ins = Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)))
            +cm_ins = Gen.c(Sl.Code.gen(c2, se1, ke, 1n+m))
            +th = Nat.add(Nat.mul(16n, m), Nat.add(Nat.add(48n, Nat.add(By.Fields.cost(Nt.Special.of(j), nr, 5n), ch_cost)), 64n))
            +tm = Nat.add(Nat.mul(16n, 1n+m), Nat.add(cm_cost, 64n))
            +T = Nat.add(Nat.mul(16n, m), Nat.add(cost, 64n))
            +harm : Le(Nat.mul(16n, Out.top(Cd.Ins.code(arm_ins, 1n+m, r))), Nat.max(Nat.max(Nat.mul(16n, 3n+m), Nat.max(th, tm)), Nat.mul(16n, Out.top(r)))) =
              (%Equal.sym(Nt.Ins, arm_ins,
                 Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)),
                   Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins),
                 gen.or3.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(c2, se1, ke, 1n+m),
                   x1 => x2 => x3 => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)), x1, x2, x3))) :
                Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, 1n+m, r))), Nat.max(Nat.max(Nat.mul(16n, 3n+m), Nat.max(th, tm)), Nat.mul(16n, Out.top(r))));
               %Equal.sym(Nt.Exp, Sl.Env.at(se1, n), Nt.Exp.loc{m}, eat) :
                Le(Nat.mul(16n, Out.top(Cd.Ins.code(Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), _), Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, _, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins), 1n+m, r))), Nat.max(Nat.max(Nat.mul(16n, 3n+m), Nat.max(th, tm)), Nat.mul(16n, Out.top(r))));
               arm.ins.top16(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Tree.named(j), m, ch_ins, cm_ins, 1n+m, r, th, tm,
                 +q => self.top.arm.gen(Sl.Tree.of(j, nr), Nt.Special.of(j), nr, j, n, m, se1, ke, c1, ch_cost, {==}, {==}, hs1, hn1, hlt,
                   +se2 => +m2 => +q0 => +hs2 => +hn2 => (%ec1 : SelfTopBound(_, se2, ke, m2, q0, ch_cost); code.self_top(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u, se2, ke, m2, q0, knh, k, False{}, hh_slim, hs2, hke, hn2, he_h, hk)), q),
                 (%ec2 : SelfTopBound(_, se1, ke, 1n+m, r, cm_cost); code.self_top(m0, o, fenv, 1n+n, bs2, u2, se1, ke, 1n+m, r, kn, k, False{}, hm_slim, hs1, hke, hn1, he, hk))))
            +hth : Le(th, T) = Li.le([m, By.Atom.price(a, kn, 5n), By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{48n}, Li.P{Li.V{2n}, Li.V{4n}}}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{146n}, Li.P{Li.M{3n, Li.V{1n}}, Li.P{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}}}, Li.C{64n}}}, {==})
            +htm : Le(tm, T) = Li.le([m, By.Atom.price(a, kn, 5n), By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.P{Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.V{5n}, Li.C{64n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{146n}, Li.P{Li.M{3n, Li.V{1n}}, Li.P{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}}}, Li.C{64n}}}, {==})
            +hm3 : Le(Nat.mul(16n, 3n+m), T) = Li.le([m, By.Atom.price(a, kn, 5n), By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.M{16n, Li.P{Li.C{3n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.P{Li.C{146n}, Li.P{Li.M{3n, Li.V{1n}}, Li.P{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}}}, Li.C{64n}}}, {==})
            +harm2 : Le(Nat.mul(16n, Out.top(Cd.Ins.code(arm_ins, 1n+m, r))), Nat.max(T, Nat.mul(16n, Out.top(r)))) =
              K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(arm_ins, 1n+m, r))),
                Nat.max(Nat.max(Nat.mul(16n, 3n+m), Nat.max(th, tm)), Nat.mul(16n, Out.top(r))),
                Nat.max(T, Nat.mul(16n, Out.top(r))), harm,
                max.mono(Nat.max(Nat.mul(16n, 3n+m), Nat.max(th, tm)), T, Nat.mul(16n, Out.top(r)), Nat.mul(16n, Out.top(r)),
                  As.max.le(Nat.mul(16n, 3n+m), Nat.max(th, tm), T, hm3, As.max.le(th, tm, T, hth, htm)), K.le.refl(Nat.mul(16n, Out.top(r)))))
            +hfix = ins.fix1.top(Nt.Test.is_ctor{}, ex, ex, Sl.Rt.norm(), arm_ins, m, r, hex, hex)
            %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}}, senv, ke, m)),
              Sl.Ins.norm(ex, arm_ins),
              gen.with.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m), Fl.Norm.room(), c => Sl.Ins.norm(ex, c))) :
              Le(Nat.mul(16n, Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(16n, Out.top(r))))
            K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r))),
              Nat.mul(16n, Nat.max(1n+m, Out.top(Cd.Ins.code(arm_ins, 1n+m, r)))), Nat.max(T, Nat.mul(16n, Out.top(r))),
              Li.le([Out.top(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r)), Nat.max(1n+m, Out.top(Cd.Ins.code(arm_ins, 1n+m, r)))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (hfix, {==})),
              mul16.max.le(1n+m, Out.top(Cd.Ins.code(arm_ins, 1n+m, r)), Nat.max(T, Nat.mul(16n, Out.top(r))),
                K.le.trans(Nat.mul(16n, 1n+m), T, Nat.max(T, Nat.mul(16n, Out.top(r))),
                  Li.le([m, cost], Nil{}, Li.M{16n, Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, {==}),
                  As.max.l(T, Nat.mul(16n, Out.top(r)))), harm2))))
    case Cd0.Code.cut{+as, +d} hd_slim:
      code.self_top(d, o, Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), n, bs, u, senv, ke, m, r, By.Atoms.know(as, kn), k, late,
        hd_slim, hs, hke, hn, env.match.cut(as, fenv, kn, he), hk)

# Section 3b: BothBound (4 * By.Code.cost words + 16 * Blocks.top0), block.both, code.both
# ----------------------------------------------------------------------------------------

def fun.of.zero.w(+f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  {Body.len(Cd.Fun.body(Sl.Fun.of(0n, f, n, c))) == 1n+Out.w(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})) : Nat}:
  out.body.len(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n)

def fun.of.zero.top(+f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  {Body.top(Cd.Fun.body(Sl.Fun.of(0n, f, n, c))) == Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})) : Nat}:
  out.body.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n)

def fun.words.eq(q: Bool) -> {Sl.Fun.words(q) == By.Fun.words(q) : Nat}:
  match q:
    case False{}:
      {==}
    case True{}:
      {==}

def fun.words.le4(q: Bool) -> Le(Sl.Fun.words(q), 4n):
  match q:
    case False{}:
      {==}
    case True{}:
      {==}

def two.ge(q: Bool, +a: Nat, +b: Nat, ha: Le(a, b)) -> Le(a, By.Two(q, a, b)):
  match q:
    case False{}:
      K.le.refl(a)
    case True{}:
      ha

def le.sub.add(a: Nat, b: Nat) -> Le(a, Nat.add(Nat.sub(a, b), b)):
  match a b:
    case 0n _:
      K.le.of_zero(Nat.add(0n, b))
    case 1n+(+p) 0n:
      Li.le([p], Nil{}, Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{0n}}, {==})
    case 1n+(+p) 1n+(+q):
      Li.le([p, Nat.sub(p, q), q], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.P{Li.C{1n}, Li.V{2n}}}, (le.sub.add(p, q), {==}))

def fun.cost.x1(+nw: Nat, +x1: Nat, +x2: Nat, +x3: Nat) ->
  Le(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)), By.Fun.cost(nw, x1, x2, x3)):
  As.max.l(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)),
    Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), x3)), 5000n)))

def fun.cost.x3(+nw: Nat, +x1: Nat, +x2: Nat, +x3: Nat) ->
  Le(x3, Nat.add(By.Fun.cost(nw, x1, x2, x3), 5000n)):
  +a = Nat.add(61n, Nat.add(Nat.mul(2n, nw), x3))
  +m2 = Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(a, 5000n))
  +hsub : Le(Nat.sub(a, 5000n), By.Fun.cost(nw, x1, x2, x3)) =
    K.le.trans(Nat.sub(a, 5000n), m2, By.Fun.cost(nw, x1, x2, x3),
      As.max.r(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), x2)), 123n), Nat.sub(a, 5000n)),
      As.max.r(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x1)), m2))
  Li.le([nw, x3, Nat.sub(a, 5000n), By.Fun.cost(nw, x1, x2, x3)], [Li.F{Li.P{Li.C{61n}, Li.P{Li.M{2n, Li.V{0n}}, Li.V{1n}}}, Li.P{Li.V{2n}, Li.C{5000n}}},
     Li.F{Li.V{2n}, Li.V{3n}}], Li.V{1n}, Li.P{Li.V{3n}, Li.C{5000n}}, (le.sub.add(a, 5000n), (hsub, {==})))

def hold.cost.eq.r1(cnt: Nat, +xs: List<&2, By.Know>, +b: Nat, f: By.Know -> Bool -> Nat, +late: Bool) ->
  {Bool.pick(Nat, Nat.is_eq(cnt, 0n), Nat.add(b, f(By.Know.imm{}, late)), Nat.add(Nat.add(28n, By.Caps.cost(xs, 1n, 2n)), Nat.add(b, f(By.Know.loc(1n), True{})))) ==
   Nat.add(By.Hold.cost(cnt, 1n, 2n, xs), Nat.add(b, f(By.Hold.know(cnt, 1n), By.Hold.late(cnt, late)))) : Nat}:
  match cnt:
    case 0n:
      {==}
    case 1n+_:
      {==}

def BothBound(rf: Fa.Flat, senv: Sl.Env, ke: Nt.Exp, m: Nat, r: Cd.Out, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  K.P2(
    Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Flat.bs(rf))),
       Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs)))),
    Le(Nat.mul(16n, Blocks.top0(Flat.bs(rf))),
       Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))

def BlockBound(fn: Nt.Fn, w: Fl.Way, nb: Nat, rf: Fa.Flat, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  K.P2(
    Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}))), Blocks.w(Flat.bs(rf))),
       Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
    Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}))), Blocks.top0(Flat.bs(rf)))),
       Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))

def both.up(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, c1), +hle: Le(c1, c2)) ->
  BothBound(rf, senv, ke, m, r, bs, c2):
  (hw, ht) = h
  (Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Flat.bs(rf)), c1, c2, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{2n}}, Li.P{Li.V{4n}, Li.V{5n}}}},
      Li.W{4n, Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}, (hw, (hle, {==}))),
   K.le.trans(Nat.mul(16n, Blocks.top0(Flat.bs(rf))), Nat.max(Nat.add(c1, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(c2, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht,
     max.mono(Nat.add(c1, 5256n), Nat.add(c2, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
       Li.le([c1, c2], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hle, {==})),
       K.le.refl(Nat.mul(16n, Blocks.top0(bs))))))

def both.leaf(+c: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  hw: Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(Nat.mul(4n, cost), Out.w(r)))) ->
  BothBound(Fa.Flat{c, bs, u}, senv, ke, m, r, bs, cost):
  (Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Blocks.w(bs), cost, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.M{4n, Li.V{2n}}, Li.V{3n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{1n}}}, (hw, {==})),
   As.max.r(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))))

def both.stuck(+senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  hc: Le(2n, cost)) -> BothBound(Fa.Flat.stuck(bs, u), senv, ke, m, r, bs, cost):
  both.leaf(Fl.Code.stuck{}, senv, ke, m, r, bs, u, cost,
    Li.le([Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), cost, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{2n}}}, Li.W{4n, Li.C{2n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.M{4n, Li.V{1n}}, Li.V{2n}}, (ins.stuck.w(m, r), (hc, {==}))))

def both.step(+c: Fl.Code, +c0: Fl.Code, +senv: Sl.Env, +se2: Sl.Env, +ke: Nt.Exp, +m: Nat, +m2: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +addw: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, m2)), m2, r)))),
  hsub: BothBound(Fa.Flat{c0, bs2, u2}, se2, ke, m2, r, bs, csub),
  hcw: Le(Nat.add(addw, Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hct: Le(csub, cost)) ->
  BothBound(Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  (hw, ht) = hsub
  (Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, m2)), m2, r)), Blocks.w(bs2), addw, csub, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.V{3n}, Li.V{1n}}},
      Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{6n}, Li.V{7n}}}},
      Li.F{Li.P{Li.V{3n}, Li.M{4n, Li.V{4n}}}, Li.M{4n, Li.V{5n}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{6n}, Li.V{7n}}}, (h1, (hw, (hcw, {==})))),
   K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht,
     max.mono(Nat.add(csub, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
       Li.le([csub, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hct, {==})),
       K.le.refl(Nat.mul(16n, Blocks.top0(bs))))))

def flat.with.both(rf: Fa.Flat, f: Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  hstuck: BothBound(rf, senv, ke, m, r, bs, csub),
  hct: Le(csub, cost),
  hgo: @+c0: Fl.Code -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {rf == Fa.Flat{c0, bs2, u2} : Fa.Flat} -> BothBound(Fa.Flat{f(c0), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.with(rf, f), senv, ke, m, r, bs, cost):
  match rf hstuck hgo:
    case Fa.Flat{Fl.Code.stuck{}, +bs2, +u2} hs _:
      both.up(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, csub, cost, hs, hct)
    case Fa.Flat{Fl.Code.op{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.op{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.push{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.push{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.open{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.open{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.split{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.split{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.unpair{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.unpair{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.pair{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.pair{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.data{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.data{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.rfl{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.rfl{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.mat{a, b, d, e}, +bs2, +u2} _ g:
      g(Fl.Code.mat{a, b, d, e}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.norm{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.norm{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.arm{a, b, d, e, h, i}, +bs2, +u2} _ g:
      g(Fl.Code.arm{a, b, d, e, h, i}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.more{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.more{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.num{a, b, d, e}, +bs2, +u2} _ g:
      g(Fl.Code.num{a, b, d, e}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.test{a, b, d, e, h}, +bs2, +u2} _ g:
      g(Fl.Code.test{a, b, d, e, h}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.len{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.len{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.at{a, b, d, e, h}, +bs2, +u2} _ g:
      g(Fl.Code.at{a, b, d, e, h}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.put{a, b, d, e, h, i}, +bs2, +u2} _ g:
      g(Fl.Code.put{a, b, d, e, h, i}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.ret{a}, +bs2, +u2} _ g:
      g(Fl.Code.ret{a}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.eval{a}, +bs2, +u2} _ g:
      g(Fl.Code.eval{a}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.app{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.app{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.apply{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.apply{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.jump{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.jump{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.min{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.min{a, b}, bs2, u2, {==})

def flat.or.both.stuck(+se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat, +ch: Nat, +cm: Nat, +cost: Nat,
  h1: BothBound(Fa.Flat{Fl.Code.stuck{}, bs1, u1}, se1, ke, m1, Cd.Out{0, m1, Nil{}}, bs, ch),
  h2: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke, m2, r, bs1, cm),
  +hsum: Le(Nat.add(ch, cm), cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  (hw1, ht1) = h1
  (hw2, ht2) = h2
  +hch : Le(ch, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{1n}, Li.V{2n}, (hsum, {==}))
  (Li.le([Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs2), Out.w(Cd.Ins.code(Sl.Ins.stuck(), m1, Cd.Out{0, m1, Nil{}})), Blocks.w(bs1), ch, cm, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.C{0n}, Li.V{8n}}}},
      Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{7n}, Li.V{3n}}}},
      Li.W{4n, Li.P{Li.V{4n}, Li.V{5n}}, Li.V{6n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{6n}}, Li.P{Li.V{7n}, Li.V{8n}}}, (hw1, (hw2, (hsum, {==})))),
   K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cm, 5256n), Nat.mul(16n, Blocks.top0(bs1))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht2,
     As.max.le(Nat.add(cm, 5256n), Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
       K.le.trans(Nat.add(cm, 5256n), Nat.add(cost, 5256n), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
         Li.le([cm, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hcm, {==})),
         As.max.l(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
       K.le.trans(Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(ch, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht1,
         max.mono(Nat.add(ch, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
           Li.le([ch, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hch, {==})),
           K.le.refl(Nat.mul(16n, Blocks.top0(bs))))))))

def flat.or.both.go(c1: Fl.Code, c2: Fl.Code, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  hst: @+q: Cd.Out -> BothBound(Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch),
  hs2: @+q: Cd.Out -> BothBound(Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm),
  +hsum: Le(Nat.add(ch, cm), cost),
  g: (@+q: Cd.Out -> BothBound(Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
     (@+q: Cd.Out -> BothBound(Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
     BothBound(Fa.Flat{f(c1, c2), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat{Fa.Code.or(c1, c2, f), bs2, u2}, senv, ke, m, r, bs, cost):
  match c1 c2 hst hs2 g:
    case Fl.Code.stuck{} Fl.Code.stuck{} h1 h2 _:
      flat.or.both.stuck(se1, m1, se2, m2, senv, ke, m, r, bs, bs1, u1, bs2, u2, ch, cm, cost, h1(Cd.Out{0, m1, Nil{}}), h2(r), hsum)
    case Fl.Code.stuck{} Fl.Code.op{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.push{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.open{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.split{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.unpair{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.pair{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.data{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.rfl{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.mat{a, b, d, e} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.norm{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.arm{a, b, d, e, h, i} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.more{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.num{a, b, d, e} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.test{a, b, d, e, h} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.len{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.at{a, b, d, e, h} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.put{a, b, d, e, h, i} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.ret{a} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.eval{a} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.app{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.apply{a, b, d} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.jump{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.stuck{} Fl.Code.min{a, b} h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.op{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.push{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.open{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.split{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.unpair{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.pair{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.data{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.rfl{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.mat{_, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.norm{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.arm{_, _, _, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.more{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.num{_, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.test{_, _, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.len{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.at{_, _, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.put{_, _, _, _, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.ret{_} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.eval{_} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.app{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.apply{_, _, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.jump{_, _} _ h1 h2 g0:
      g0(h1, h2)
    case Fl.Code.min{_, _} _ h1 h2 g0:
      g0(h1, h2)

def flat.or.both.of(r2: Fa.Flat, +c1: Fl.Code, +bs1: List<&2, Fl.Block>, +u1: Nat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  hst: @+q: Cd.Out -> BothBound(Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch),
  hst2: @+q: Cd.Out -> BothBound(r2, se2, ke, m2, q, bs1, cm),
  +hsum: Le(Nat.add(ch, cm), cost),
  hgo: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+c2: Fl.Code -> {r2 == Fa.Flat{c2, bs2, u2} : Fa.Flat} ->
    (@+q: Cd.Out -> BothBound(Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
    (@+q: Cd.Out -> BothBound(Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
    BothBound(Fa.Flat{f(c1, c2), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.or.of(r2, c1, f), senv, ke, m, r, bs, cost):
  match r2 hst2 hgo:
    case Fa.Flat{+c2, +bs2, +u2} hs2 g:
      flat.or.both.go(c1, c2, bs1, u1, bs2, u2, f, se1, m1, se2, m2, senv, ke, m, r, bs, ch, cm, cost, hst, hs2, hsum, g(bs2, u2, c2, {==}))

def flat.or.both(r1: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  hst1: @+q: Cd.Out -> BothBound(r1, se1, ke, m1, q, bs, ch),
  hst2: @+bs1: List<&2, Fl.Block> -> @+u1: Nat -> @+q: Cd.Out -> BothBound(next(bs1, u1), se2, ke, m2, q, bs1, cm),
  +hsum: Le(Nat.add(ch, cm), cost),
  hgo: @+bs1: List<&2, Fl.Block> -> @+u1: Nat -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+c1: Fl.Code -> @+c2: Fl.Code ->
    {r1 == Fa.Flat{c1, bs1, u1} : Fa.Flat} -> {next(bs1, u1) == Fa.Flat{c2, bs2, u2} : Fa.Flat} ->
    (@+q: Cd.Out -> BothBound(Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
    (@+q: Cd.Out -> BothBound(Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
    BothBound(Fa.Flat{f(c1, c2), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.or(r1, next, f), senv, ke, m, r, bs, cost):
  match r1 hst1 hgo:
    case Fa.Flat{+c1, +bs1, +u1} h1 g:
      flat.or.both.of(next(bs1, u1), c1, bs1, u1, f, se1, m1, se2, m2, senv, ke, m, r, bs, ch, cm, cost, h1, hst2(bs1, u1), hsum,
        +bs2 => +u2 => +c2 => ec2 => g(bs1, u1, bs2, u2, c1, c2, {==}, ec2))

# BothBound for Call.code
def both.call(fit: Maybe<&2, List<&2, Fl.Atom>>, +ds: List<&2, Bool>, +fn: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat,
  efit: {Fa.Atoms.fit(ds, as) == fit : Maybe<&2, List<&2, Fl.Atom>>},
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  hc: Le(Nat.add(20n, Nat.mul(31n, List.length(&2, Fl.Atom, as))), Nat.mul(4n, cost))) ->
  BothBound(Fa.Flat{Fa.Call.code(fit, fn, as, n), bs, u}, senv, ke, m, r, bs, cost):
  match fit efit:
    case Some{+xs} eqxs:
      +es : List<&2, Nt.Exp> = List.append(&2, Nt.Exp, Sl.Atom.exps(senv, xs), [ke])
      +hes : {ExpsSimple(es) == True{} : Bool} =
        exps.simple.app(Sl.Atom.exps(senv, xs), [ke], atoms.simple(senv, xs, hs), K.and.i(Simple(ke), True{}, hke, {==}))
      +elen : {List.length(&2, Nt.Exp, es) == Nat.add(List.length(&2, Fl.Atom, xs), 1n) : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Exp, es),
          Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n),
          Nat.add(List.length(&2, Fl.Atom, xs), 1n),
          K.len.app(Nt.Exp, Sl.Atom.exps(senv, xs), [ke]),
          Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), List.length(&2, Fl.Atom, xs), atom.exps.len(senv, xs)))
      +hj : Le(Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), Nat.add(4n, Nat.add(Nat.mul(8n, Nat.add(List.length(&2, Fl.Atom, xs), 1n)), Out.w(r)))) =
        (%elen : Le(Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), Nat.add(4n, Nat.add(Nat.mul(8n, _), Out.w(r))));
         jump.put.w(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, hes))
      both.leaf(Fl.Code.jump{Nt.Fn.call(fn), xs}, senv, ke, m, r, bs, u, cost,
        Li.le([Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), List.length(&2, Fl.Atom, xs), List.length(&2, Fl.Atom, as), cost, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{4n}, Li.P{Li.M{8n, Li.P{Li.V{1n}, Li.C{1n}}}, Li.V{4n}}}},
           Li.W{8n, Li.V{1n}, Li.V{2n}},
           Li.F{Li.P{Li.C{20n}, Li.M{31n, Li.V{2n}}}, Li.M{4n, Li.V{3n}}}], Li.V{0n}, Li.P{Li.M{4n, Li.V{3n}}, Li.V{4n}}, (hj, (atoms.fit.len(ds, as, xs, eqxs), (hc, {==})))))
    case None{} _:
      +hal : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, p => m0 => ListCont.app(ListCont.jump{Nt.Fn.tree(fn), Nil{}}, p, m0)), senv, ke, m)), m, r)),
                Nat.add(Nat.mul(31n, List.length(&2, Fl.Atom, as)), Nat.add(20n, Out.w(r)))) =
        atoms.list.w(as, n, senv, ke, m, r, 20n, hs, ListCont.jump{Nt.Fn.tree(fn), Nil{}},
          +p => +n2 => +se2 => +m2 => +hs2 =>
            jump.put.w([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(fn)}, 0n, m2, r,
              K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
      both.leaf(Fa.Atoms.list(as, n, p => m0 => Fl.Code.jump{Nt.Fn.tree(fn), [p]}), senv, ke, m, r, bs, u, cost,
        Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, p => m0 => Fl.Code.jump{Nt.Fn.tree(fn), [p]}), senv, ke, m)), m, r)), List.length(&2, Fl.Atom, as), cost, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.M{31n, Li.V{1n}}, Li.P{Li.C{20n}, Li.V{3n}}}},
           Li.F{Li.P{Li.C{20n}, Li.M{31n, Li.V{1n}}}, Li.M{4n, Li.V{2n}}}], Li.V{0n}, Li.P{Li.M{4n, Li.V{2n}}, Li.V{3n}}, (hal, (hc, {==}))))

def gen.fun.w(g: Sl.Gen, +f: Nt.Fn, +nw: Nat) ->
  Le(Body.len(Cd.Fun.body(Sl.Gen.fun(g, f, nw))), Nat.add(45n, Nat.add(Nat.mul(8n, nw), Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))))):
  match g:
    case Sl.Gen{+gc, +gm}:
      fun.of.w(gm, f, nw, gc)

def gen.fun.top(g: Sl.Gen, +f: Nt.Fn, +nw: Nat) ->
  Le(Body.top(Cd.Fun.body(Sl.Gen.fun(g, f, nw))), Nat.max(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))):
  match g:
    case Sl.Gen{+gc, +gm}:
      fun.of.top(gm, f, nw, gc)

def block.bound.w(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +rf: Fa.Flat, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BlockBound(fn, w, nb, rf, bs, cost)) ->
  Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}))), Blocks.w(Flat.bs(rf))),
     Nat.add(Nat.mul(4n, cost), Blocks.w(bs))):
  (hw, _) = h
  hw

def block.bound.top(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +rf: Fa.Flat, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BlockBound(fn, w, nb, rf, bs, cost)) ->
  Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}))), Blocks.top0(Flat.bs(rf)))),
     Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))):
  (_, ht) = h
  ht

def both.bound.w(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, cost)) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Flat.bs(rf))),
     Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs)))):
  (hw, _) = h
  hw

def both.bound.top(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, cost)) ->
  Le(Nat.mul(16n, Blocks.top0(Flat.bs(rf))),
     Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))):
  (_, ht) = h
  ht

# BothBound for Block.cost (block.both.fun + 4 special cases + block.both)
def block.both.fun(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +bs: List<&2, Fl.Block>,
  +x1: Nat, +x2: Nat, +x3: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}) == Sl.Gen.fun(Sl.Code.gen(Flat.c(rf), senv, ke, nw), fn, nw) : Nt.Fun},
  +hnw: Le(nw, 4n),
  hb: BothBound(rf, senv, ke, nw, Cd.Out{0, nw, Nil{}}, bs, x1),
  ht: SelfTopBound(Flat.c(rf), senv, ke, nw, Cd.Out{0, nw, Nil{}}, x3)) ->
  BlockBound(fn, w, nb, rf, bs, By.Fun.cost(nw, x1, x2, x3)):
  (hbw, hbt) = hb
  +g = Sl.Code.gen(Flat.c(rf), senv, ke, nw)
  +fc = By.Fun.cost(nw, x1, x2, x3)
  +hlen = gen.fun.w(g, fn, nw)
  +htop = gen.fun.top(g, fn, nw)
  +hfc1 = fun.cost.x1(nw, x1, x2, x3)
  +hfc3 = fun.cost.x3(nw, x1, x2, x3)
  +hw_out : Le(Nat.add(Body.len(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.w(Flat.bs(rf))), Nat.add(Nat.mul(4n, fc), Blocks.w(bs))) =
    Li.le([Body.len(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Blocks.w(Flat.bs(rf)), nw, x1, fc, Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.V{3n}}, Li.V{1n}}}},
       Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.C{0n}, Li.V{6n}}}},
       Li.W{4n, Li.P{Li.C{42n}, Li.P{Li.M{2n, Li.V{3n}}, Li.V{4n}}}, Li.V{5n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.V{6n}}, (hlen, (hbw, (hfc1, {==}))))
  +ht_self : Le(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), Nat.add(fc, 5256n)) =
    K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))),
      Nat.max(Nat.add(Nat.mul(16n, nw), Nat.add(x3, 64n)), Nat.mul(16n, nw)), Nat.add(fc, 5256n), ht,
      As.max.le(Nat.add(Nat.mul(16n, nw), Nat.add(x3, 64n)), Nat.mul(16n, nw), Nat.add(fc, 5256n),
        Li.le([nw, x3, fc], [Li.W{16n, Li.V{0n}, Li.C{4n}}, Li.F{Li.V{1n}, Li.P{Li.V{2n}, Li.C{5000n}}}], Li.P{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{64n}}}, Li.P{Li.V{2n}, Li.C{5256n}}, (hnw, (hfc3, {==}))),
        Li.le([nw, fc], [Li.W{16n, Li.V{0n}, Li.C{4n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hnw, {==}))))
  +ht_body : Le(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))), Nat.add(fc, 5256n)) =
    K.le.trans(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))),
      Nat.mul(16n, Nat.max(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))), Nat.add(fc, 5256n),
      Li.le([Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Nat.max(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (htop, {==})),
      mul16.max.le(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(fc, 5256n),
        Li.le([nw, fc], [Li.W{16n, Li.V{0n}, Li.C{4n}}], Li.M{16n, Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hnw, {==})),
        ht_self))
  +ht_bs : Le(Nat.mul(16n, Blocks.top0(Flat.bs(rf))), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs)))) =
    K.le.trans(Nat.mul(16n, Blocks.top0(Flat.bs(rf))), Nat.max(Nat.add(x1, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs))), hbt,
      max.mono(Nat.add(x1, 5256n), Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
        Li.le([nw, x1, fc], [Li.F{Li.P{Li.C{42n}, Li.P{Li.M{2n, Li.V{0n}}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.V{1n}, Li.C{5256n}}, Li.P{Li.V{2n}, Li.C{5256n}}, (hfc1, {==})),
        K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))
  +ht_out : Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.top0(Flat.bs(rf)))), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs)))) =
    mul16.max.le(Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.top0(Flat.bs(rf)), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs))),
      K.le.trans(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))), Nat.add(fc, 5256n), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs))),
        ht_body, As.max.l(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
      ht_bs)
  %Equal.sym(Nt.Fun, Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(rf)}), Sl.Gen.fun(g, fn, nw), efun) :
    K.P2(Le(Nat.add(Body.len(Cd.Fun.body(_)), Blocks.w(Flat.bs(rf))), Nat.add(Nat.mul(4n, fc), Blocks.w(bs))),
         Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(_)), Blocks.top0(Flat.bs(rf)))), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, Blocks.top0(bs)))))
  (hw_out, ht_out)

def block.both.zero.simple(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +c: Fl.Code, +ins: Nt.Ins, +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat, +wb: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, c}) == Sl.Fun.of(0n, fn, nw, ins) : Nt.Fun},
  hw: Le(Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), wb),
  hwb: Le(1n+wb, Nat.mul(4n, cost)),
  ht: Le(Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), 8n)) ->
  BlockBound(fn, w, nb, Fa.Flat{c, bs, u}, bs, cost):
  %Equal.sym(Nt.Fun, Sl.Block.fun(Fl.Block{fn, w, nb, c}), Sl.Fun.of(0n, fn, nw, ins), efun) :
    K.P2(Le(Nat.add(Body.len(Cd.Fun.body(_)), Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(_)), Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))
  %Equal.sym(Nat, Body.len(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), 1n+Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), fun.of.zero.w(fn, nw, ins)) :
    K.P2(Le(Nat.add(_, Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))
  %Equal.sym(Nat, Body.top(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), fun.of.zero.top(fn, nw, ins)) :
    K.P2(Le(Nat.add(1n+Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(16n, Nat.max(_, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))
  (Li.le([Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), wb, cost, Blocks.w(bs)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.P{Li.C{1n}, Li.V{1n}}, Li.M{4n, Li.V{2n}}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{3n}}, Li.P{Li.M{4n, Li.V{2n}}, Li.V{3n}}, (hw, (hwb, {==}))),
   mul16.max.le(Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), Blocks.top0(bs), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
     K.le.trans(Nat.mul(16n, Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}}))), Nat.add(cost, 5256n), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
       Li.le([Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), cost], [Li.W{16n, Li.V{0n}, Li.C{8n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (ht, {==})),
       As.max.l(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
     As.max.r(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))))

def block.both(f: Cd0.Code, +o: Fa.Place, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +kn: List<&2, By.Know>, +kf: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u))}) == Sl.Gen.fun(Sl.Code.gen(Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u)), senv, ke, nw), fn, nw) : Nt.Fun},
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hnw: Le(nw, 4n), +hkf: Le(2n, kf),
  hb: BothBound(Fa.Code.flat(f, o, fenv, n, bs, u), senv, ke, nw, Cd.Out{0, nw, Nil{}}, bs, x1),
  ht: SelfTopBound(Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u)), senv, ke, nw, Cd.Out{0, nw, Nil{}}, x3)) ->
  BlockBound(fn, w, nb, Fa.Code.flat(f, o, fenv, n, bs, u), bs, By.Block.cost(f, kn, nw, kf, x1, x2, x3)):
  match f efun hb ht:
    case Cd0.Code.apply{+t, +ff, +p} ef _ _:
      +e1 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +e2 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p))
      +es = {[e1, e2, ke] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(e1), Simple(e2) && (Simple(ke) && True{}), atom.simple(senv, Fa.Atom.flat(fenv, ff), hs),
               K.and.i(Simple(e2), Simple(ke) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, p), hs), K.and.i(Simple(ke), True{}, hke, {==})))
      block.both.zero.simple(fn, w, nb, Fl.Code.apply{t, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, p)},
        Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t)}, es}, senv, ke, nw, bs, u,
        Nat.add(13n, Nat.add(kf, Nat.add(By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n)))), 28n, ef,
        jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes),
        Li.le([kf, By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n)], [Li.W{4n, Li.C{2n}, Li.V{0n}}], Li.C{29n}, Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, (hkf, {==})),
        K.le.trans(Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), 8n,
          jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes),
          As.max.le(2n+nw, nw, 8n,
            Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{8n}, (hnw, {==})),
            Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.V{0n}, Li.C{8n}, (hnw, {==})))))
    case Cd0.Code.min{+a, +b} ef _ _:
      +e1 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +e2 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
      +es = {[e1, e2] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(e1), Simple(e2) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(e2), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
      +if_ins : Nt.Ins = Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke)}
      +o_if = Cd.Ins.code(if_ins, 1n+nw, Cd.Out{0, nw, Nil{}})
      +o_call = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if)
      +hw_if : Le(Out.w(o_if), 64n) =
        ins.if.simple.w(Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke), 1n+nw, Cd.Out{0, nw, Nil{}}, 6n, 36n, {==}, {==},
          +q => ins.stuck.w(1n+nw, q), ins.give.w(Nt.Exp.loc{nw}, ke, 1n+nw, Cd.Out{0, nw, Nil{}}, {==}, hke))
      +hw_call : Le(Out.w(o_call), 86n) =
        Li.le([Out.w(o_call), Out.w(o_if)], [Li.F{Li.V{0n}, Li.P{Li.C{22n}, Li.V{1n}}}, Li.F{Li.V{1n}, Li.C{64n}}], Li.V{0n}, Li.C{86n}, (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if, hes), (hw_if, {==})))
      +ht_if : Le(Out.top(o_if), 8n) =
        K.le.trans(Out.top(o_if), Nat.max(Nat.max(2n+nw, Nat.max(0n, 3n+nw)), nw), 8n,
          ins.if.simple.top(Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke), 1n+nw, Cd.Out{0, nw, Nil{}}, 0n, 3n+nw, {==}, {==},
            +q => (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+nw, q)), Out.top(q), ins.stuck.top(1n+nw, q)) : Le(_, Nat.max(0n, Out.top(q))); As.max.r(0n, Out.top(q))),
            ins.give.top(Nt.Exp.loc{nw}, ke, 1n+nw, Cd.Out{0, nw, Nil{}}, {==}, hke)),
          As.max.le(Nat.max(2n+nw, Nat.max(0n, 3n+nw)), nw, 8n,
            As.max.le(2n+nw, Nat.max(0n, 3n+nw), 8n,
              Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{8n}, (hnw, {==})),
              As.max.le(0n, 3n+nw, 8n, {==}, Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{3n}, Li.V{0n}}, Li.C{8n}, (hnw, {==})))),
            Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.V{0n}, Li.C{8n}, (hnw, {==}))))
      +ht_call : Le(Out.top(o_call), 8n) =
        K.le.trans(Out.top(o_call), Nat.max(Nat.max(1n+nw, 1n+nw), Out.top(o_if)), 8n,
          call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if, hes),
          As.max.le(Nat.max(1n+nw, 1n+nw), Out.top(o_if), 8n,
            As.max.le(1n+nw, 1n+nw, 8n,
              Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{8n}, (hnw, {==})),
              Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{8n}, (hnw, {==}))),
            ht_if))
      block.both.zero.simple(fn, w, nb, Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)},
        Nt.Ins.call{Sl.Rt.min(), es, if_ins}, senv, ke, nw, bs, u,
        Nat.add(36n, Nat.add(Nat.mul(2n, kf), Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), 86n, ef, hw_call,
        Li.le([kf, By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)], [Li.W{8n, Li.C{2n}, Li.V{0n}}], Li.C{87n}, Li.M{4n, Li.P{Li.C{36n}, Li.P{Li.M{2n, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}}}, (hkf, {==})),
        ht_call)
    case Cd0.Code.app{+q, +ff, +a} ef _ _:
      +ef0 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +ea0 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +hef = atom.simple(senv, Fa.Atom.flat(fenv, ff), hs)
      +hea = atom.simple(senv, Fa.Atom.flat(fenv, a), hs)
      block.both.zero.simple(fn, w, nb, Fl.Code.app{q, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, a)},
        Sl.Ins.app(q, ef0, ea0, ke), senv, ke, nw, bs, u,
        Nat.add(By.Two(q, 42n, 50n), Nat.add(kf, Nat.add(Nat.mul(5n, By.Atom.price(ff, kn, 1n)), By.Atom.price(a, kn, 1n)))), 106n, ef,
        ins.app.w(q, ef0, ea0, ke, nw, Cd.Out{0, nw, Nil{}}, hef, hea, hke),
        Li.le([By.Two(q, 42n, 50n), kf, By.Atom.price(ff, kn, 1n), By.Atom.price(a, kn, 1n)], [Li.W{4n, Li.C{42n}, Li.V{0n}}, Li.W{4n, Li.C{2n}, Li.V{1n}}], Li.C{107n}, Li.M{4n, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.M{5n, Li.V{2n}}, Li.V{3n}}}}}, (two.ge(q, 42n, 50n, {==}), (hkf, {==}))),
        K.le.trans(Out.top(Cd.Ins.code(Sl.Ins.app(q, ef0, ea0, ke), nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), 8n,
          ins.app.top(q, ef0, ea0, ke, nw, Cd.Out{0, nw, Nil{}}, hef, hea, hke),
          As.max.le(2n+nw, nw, 8n,
            Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{8n}, (hnw, {==})),
            Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.V{0n}, Li.C{8n}, (hnw, {==})))))
    case Cd0.Code.con{+a, +b, +d1} ef hb0 ht0:
      match d1 ef hb0 ht0:
        case Cd0.Code.con{+c, +e, +d2} ef1 hb1 ht1:
          match d2 ef1 hb1 ht1:
            case Cd0.Code.cut{+as, +d3} ef2 hb2 ht2:
              match d3 ef2 hb2 ht2:
                case Cd0.Code.stuck{} ef3 _ _:
                  block.both.zero.simple(fn, w, nb, Fl.Code.stuck{}, Sl.Ins.stuck(), senv, ke, nw, bs, u, 13n, 6n, ef3,
                    ins.stuck.w(nw, Cd.Out{0, nw, Nil{}}), {==},
                    (%Equal.sym(Nat, Out.top(Cd.Ins.code(Sl.Ins.stuck(), nw, Cd.Out{0, nw, Nil{}})), nw, ins.stuck.top(nw, Cd.Out{0, nw, Nil{}})) : Le(_, 8n);
                     Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.V{0n}, Li.C{8n}, (hnw, {==}))))
                case Cd0.Code.ret{a0} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.ret{a0}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.lit{a0} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.lit{a0}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.eval{a0} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.eval{a0}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.app{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.app{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.apply{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.apply{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.min{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.min{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.call{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.call{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.jump{a0} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.jump{a0}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.push{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.push{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.clo{a0, a1, a2, a3} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.clo{a0, a1, a2, a3}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.exp{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.exp{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.pap{a0, a1, a2, a3} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.pap{a0, a1, a2, a3}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.tup{a0, a1, a2, a3} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.tup{a0, a1, a2, a3}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.con{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.con{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.open{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.open{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.split{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.split{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.unpair{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.unpair{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.data{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.data{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.rfl{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.rfl{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.mat{a0, a1, a2, a3} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.mat{a0, a1, a2, a3}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.more{a0, a1, a2} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.more{a0, a1, a2}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.case{a0, a1, a2, a3, a4} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.case{a0, a1, a2, a3, a4}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
                case Cd0.Code.cut{a0, a1} ef3 hb3 ht3:
                  block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.cut{as, Cd0.Code.cut{a0, a1}}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef3, hnw, hb3, ht3)
            case Cd0.Code.stuck{} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.stuck{}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.ret{a0} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.ret{a0}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.lit{a0} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.lit{a0}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.eval{a0} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.eval{a0}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.app{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.app{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.apply{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.apply{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.min{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.min{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.call{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.call{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.jump{a0} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.jump{a0}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.push{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.push{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.clo{a0, a1, a2, a3} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.clo{a0, a1, a2, a3}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.exp{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.exp{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.pap{a0, a1, a2, a3} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.pap{a0, a1, a2, a3}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.tup{a0, a1, a2, a3} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.tup{a0, a1, a2, a3}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.con{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.con{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.open{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.open{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.split{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.split{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.unpair{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.unpair{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.data{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.data{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.rfl{a0, a1} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.rfl{a0, a1}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.mat{a0, a1, a2, a3} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.mat{a0, a1, a2, a3}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.more{a0, a1, a2} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.more{a0, a1, a2}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
            case Cd0.Code.case{a0, a1, a2, a3, a4} ef2 hb2 ht2:
              block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, e, Cd0.Code.case{a0, a1, a2, a3, a4}}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef2, hnw, hb2, ht2)
        case Cd0.Code.stuck{} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.stuck{}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.ret{a0} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.ret{a0}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.lit{a0} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.lit{a0}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.eval{a0} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.eval{a0}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.app{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.app{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.apply{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.apply{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.min{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.min{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.call{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.call{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.jump{a0} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.jump{a0}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.push{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.push{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.clo{a0, a1, a2, a3} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.clo{a0, a1, a2, a3}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.exp{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.exp{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.pap{a0, a1, a2, a3} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.pap{a0, a1, a2, a3}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.tup{a0, a1, a2, a3} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.tup{a0, a1, a2, a3}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.open{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.open{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.split{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.split{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.unpair{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.unpair{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.data{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.data{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.rfl{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.rfl{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.mat{a0, a1, a2, a3} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.mat{a0, a1, a2, a3}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.more{a0, a1, a2} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.more{a0, a1, a2}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.case{a0, a1, a2, a3, a4} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.case{a0, a1, a2, a3, a4}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
        case Cd0.Code.cut{a0, a1} ef1 hb1 ht1:
          block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.cut{a0, a1}}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef1, hnw, hb1, ht1)
    case Cd0.Code.stuck{} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.stuck{}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.ret{a0} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.ret{a0}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.lit{a0} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.lit{a0}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.eval{a0} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.eval{a0}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.call{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.call{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.jump{a0} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.jump{a0}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.push{a0, a1, a2} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.push{a0, a1, a2}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.clo{a0, a1, a2, a3} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.clo{a0, a1, a2, a3}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.exp{a0, a1, a2} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.exp{a0, a1, a2}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.pap{a0, a1, a2, a3} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.pap{a0, a1, a2, a3}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.tup{a0, a1, a2, a3} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.tup{a0, a1, a2, a3}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.open{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.open{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.split{a0, a1, a2} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.split{a0, a1, a2}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.unpair{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.unpair{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.data{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.data{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.rfl{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.rfl{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.mat{a0, a1, a2, a3} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.mat{a0, a1, a2, a3}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.more{a0, a1, a2} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.more{a0, a1, a2}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.case{a0, a1, a2, a3, a4} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.case{a0, a1, a2, a3, a4}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)
    case Cd0.Code.cut{a0, a1} ef hb0 ht0:
      block.both.fun(fn, w, nb, Fa.Code.flat(Cd0.Code.cut{a0, a1}, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)

# Helpers for Held.env / Exp.loads simple & length
def held.env.len(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat) ->
  {List.length(&2, Nt.Exp, Sl.Held.env(n, x, l, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, i)), p, exp.loads.len(p, l, i))

def held.env.simple(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat, hx: {Simple(x) == True{} : Bool}, +hle: Le(Nat.add(n, i), 1000n)) ->
  {ExpsSimple(Sl.Held.env(n, x, l, i)) == True{} : Bool}:
  match n hle:
    case 0n _:
      {==}
    case 1n+(+p) h0:
      +hp : Le(Nat.add(p, i), 1000n) =
        Li.le([p, i], [Li.F{Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.C{1000n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.C{1000n}, (h0, {==}))
      K.and.i(Simple(x), ExpsSimple(Sl.Exp.loads(p, l, i)), hx, exp.loads.simple(p, l, i, hp))

def env.of.n(+es: List<&2, Nt.Exp>) -> {Env.n(Sl.Env.of(es)) == List.length(&2, Nt.Exp, es) : Nat}:
  Equal.trans(Nat, Env.n(Sl.Env.with(es, Sl.Env{0n, Nil{}})), Nat.add(List.length(&2, Nt.Exp, es), 0n), List.length(&2, Nt.Exp, es),
    env.with.n(es, Sl.Env{0n, Nil{}}), K.add.zero(List.length(&2, Nt.Exp, es)))

def env.of.simple(+es: List<&2, Nt.Exp>, h: {ExpsSimple(es) == True{} : Bool}) -> {ExpsSimple(Env.es(Sl.Env.of(es))) == True{} : Bool}:
  env.with.simple(es, Sl.Env{0n, Nil{}}, h, {==})

# BothBound combinators: flat.with.both2, push, clo, exp, open, apart, split, test, mat, more, arm.gen
def flat.with.both2(rf: Fa.Flat, f: Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  hst: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {rf == Fa.Flat{Fl.Code.stuck{}, bs2, u2} : Fa.Flat} -> BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost),
  hgo: @+c0: Fl.Code -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {rf == Fa.Flat{c0, bs2, u2} : Fa.Flat} -> BothBound(Fa.Flat{f(c0), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.with(rf, f), senv, ke, m, r, bs, cost):
  match rf hst hgo:
    case Fa.Flat{Fl.Code.stuck{}, +bs2, +u2} hs _:
      hs(bs2, u2, {==})
    case Fa.Flat{Fl.Code.op{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.op{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.push{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.push{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.open{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.open{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.split{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.split{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.unpair{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.unpair{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.pair{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.pair{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.data{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.data{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.rfl{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.rfl{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.mat{a, b, d, e}, +bs2, +u2} _ g:
      g(Fl.Code.mat{a, b, d, e}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.norm{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.norm{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.arm{a, b, d, e, h, i}, +bs2, +u2} _ g:
      g(Fl.Code.arm{a, b, d, e, h, i}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.more{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.more{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.num{a, b, d, e}, +bs2, +u2} _ g:
      g(Fl.Code.num{a, b, d, e}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.test{a, b, d, e, h}, +bs2, +u2} _ g:
      g(Fl.Code.test{a, b, d, e, h}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.len{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.len{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.at{a, b, d, e, h}, +bs2, +u2} _ g:
      g(Fl.Code.at{a, b, d, e, h}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.put{a, b, d, e, h, i}, +bs2, +u2} _ g:
      g(Fl.Code.put{a, b, d, e, h, i}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.ret{a}, +bs2, +u2} _ g:
      g(Fl.Code.ret{a}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.eval{a}, +bs2, +u2} _ g:
      g(Fl.Code.eval{a}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.app{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.app{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.apply{a, b, d}, +bs2, +u2} _ g:
      g(Fl.Code.apply{a, b, d}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.jump{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.jump{a, b}, bs2, u2, {==})
    case Fa.Flat{Fl.Code.min{a, b}, +bs2, +u2} _ g:
      g(Fl.Code.min{a, b}, bs2, u2, {==})

def both.stuck.from(+se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +csub: Nat, +cost: Nat,
  hsub: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, bs, csub),
  +hct: Le(csub, cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  both.up(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, csub, cost, hsub, hct)

def both.chain.top(+blk: Fl.Block, +bs0: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  hbt: Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hrt: Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))))),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))):
  K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0)))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), hrt,
    As.max.le(Nat.add(csub, 5256n), Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
      K.le.trans(Nat.add(csub, 5256n), Nat.add(cost, 5256n), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
        Li.le([csub, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hcs, {==})),
        As.max.l(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
      K.le.trans(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), hbt,
        max.mono(Nat.add(bf, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
          Li.le([bf, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hbf, {==})),
          K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))))

def both.chain.stuck(+blk: Fl.Block, +bs0: List<&2, Fl.Block>, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +bf: Nat, +csub: Nat, +cost: Nat,
  hbw: Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hr0: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, Con{blk, bs0}, csub),
  hcw: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  (hrw, hrt) = hr0
  (Li.le([Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs2), Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0), bf, csub, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{7n}, Li.P{Li.V{2n}, Li.V{3n}}}}},
      Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.V{8n}}},
      Li.F{Li.P{Li.M{4n, Li.V{4n}}, Li.M{4n, Li.V{5n}}}, Li.M{4n, Li.V{6n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{6n}}, Li.P{Li.V{7n}, Li.V{8n}}}, (hrw, (hbw, (hcw, {==})))),
   both.chain.top(blk, bs0, bs, bs2, bf, csub, cost, hbt, hrt, hbf, hcs))

def both.chain.step(+c: Fl.Code, +c0: Fl.Code, +blk: Fl.Block, +bs0: List<&2, Fl.Block>, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +addw: Nat, +bf: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke2, m2)), m2, r)))),
  hbw: Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hr0: BothBound(Fa.Flat{c0, bs2, u2}, se2, ke2, m2, r, Con{blk, bs0}, csub),
  hcw: Le(Nat.add(addw, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  (hrw, hrt) = hr0
  (Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke2, m2)), m2, r)), Blocks.w(bs2), Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0), addw, bf, csub, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.V{5n}, Li.V{1n}}},
      Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{7n}}, Li.P{Li.V{9n}, Li.P{Li.V{3n}, Li.V{4n}}}}},
      Li.F{Li.P{Li.V{3n}, Li.V{4n}}, Li.P{Li.M{4n, Li.V{6n}}, Li.V{10n}}},
      Li.F{Li.P{Li.V{5n}, Li.P{Li.M{4n, Li.V{6n}}, Li.M{4n, Li.V{7n}}}}, Li.M{4n, Li.V{8n}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{8n}}, Li.P{Li.V{9n}, Li.V{10n}}}, (h1, (hrw, (hbw, (hcw, {==}))))),
   both.chain.top(blk, bs0, bs, bs2, bf, csub, cost, hbt, hrt, hbf, hcs))

def both.push.blk(rb: Fa.Flat, +o: Fa.Place, +nb: Nat, +cas: List<&2, Fl.Atom>,
  rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.frame{}, nb, rb, bs, bf),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2), senv, Nt.Exp.loc{m}, 1n+m, r, bs2, csub),
  +hcw: Le(Nat.add(44n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  +hbf: Le(bf, cost), +hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat.block(rb, o, Fl.Way.frame{}, nb, f => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), c => Fl.Code.push{f, cas, c})), senv, ke, m, r, bs, cost):
  match rb hblk:
    case Fa.Flat{+cb, +bs0, +u0} hbl:
      +fn = Fa.Place.fn(o, u0)
      +blk : Fl.Block = Fl.Block{fn, Fl.Way.frame{}, nb, cb}
      +bs1 : List<&2, Fl.Block> = Con{blk, bs0}
      +hblf = hbl(fn)
      +hbw = block.bound.w(fn, Fl.Way.frame{}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      +hbt = block.bound.top(fn, Fl.Way.frame{}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      +hr0 = hrest(bs1, 1n+u0)
      +hcw0 : Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub)), Nat.mul(4n, cost)) =
        Li.le([bf, csub, cost], [Li.F{Li.P{Li.C{44n}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}}, Li.M{4n, Li.V{2n}}}], Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.V{2n}}, (hcw, {==}))
      flat.with.both2(rest(bs1, 1n+u0), c => Fl.Code.push{fn, cas, c}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 =>
          both.chain.stuck(blk, bs0, senv, Nt.Exp.loc{m}, 1n+m, senv, ke, m, r, bs, bs2, u2, bf, csub, cost, hbw, hbt,
            (%ec0 : BothBound(_, senv, Nt.Exp.loc{m}, 1n+m, r, bs1, csub); hr0), hcw0, hbf, hcs),
        +c0 => +bs2 => +u2 => ec0 =>
          +mf = Nat.add(2n, List.length(&2, Fl.Atom, cas))
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{mf, fn}}, Con{ke, Sl.Atom.exps(senv, cas)}}
          +hes = K.and.i(True{}, Simple(ke) && ExpsSimple(Sl.Atom.exps(senv, cas)), {==}, K.and.i(Simple(ke), ExpsSimple(Sl.Atom.exps(senv, cas)), hke, atoms.simple(senv, cas, hs)))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m)), 1n+m, r)
          +hcel : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), m, r)), Nat.add(44n, Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.frame{}, es, Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m), mf, d => Nt.Ins.cell{Nt.Cell.frame{}, es, d})) :
              Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(44n, Out.w(sub)));
             Li.le([Out.w(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)), List.length(&2, Fl.Atom, cas), Out.w(sub)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.P{Li.M{12n, Li.P{Li.C{2n}, Li.V{1n}}}, Li.V{2n}}}},
                Li.W{12n, Li.V{1n}, Li.C{1n}}], Li.V{0n}, Li.P{Li.C{44n}, Li.V{2n}}, ((%atom.exps.len(senv, cas) :
                   Le(Out.w(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)), Nat.add(8n, Nat.add(Nat.mul(12n, 2n+_), Out.w(sub))));
                 cell.put.w(Nt.Cell.frame{}, es, m, sub, hes)), (hle1, {==}))))
          both.chain.step(Fl.Code.push{fn, cas, c0}, c0, blk, bs0, senv, Nt.Exp.loc{m}, 1n+m, senv, ke, m, r, bs, bs2, u2, 44n, bf, csub, cost,
            hcel, hbw, hbt, (%ec0 : BothBound(_, senv, Nt.Exp.loc{m}, 1n+m, r, bs1, csub); hr0), hcw, hbf, hcs))

def both.push(cp: Fa.Caps, +o: Fa.Place,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, Caps.as(cp)), body(Caps.env(cp), 1n+List.length(&2, Fl.Atom, Caps.as(cp))), bs, bf),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2), senv, Nt.Exp.loc{m}, 1n+m, r, bs2, csub),
  +hcw: Le(Nat.add(44n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  +hbf: Le(bf, cost), +hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat.push(cp, o, body, rest), senv, ke, m, r, bs, cost):
  match cp hle1 hblk:
    case Fa.Caps{+cas, +cenv} h1 hbl:
      both.push.blk(body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, 1n+List.length(&2, Fl.Atom, cas), cas, rest,
        senv, ke, m, r, bs, bf, csub, cost, hs, hke, h1, hbl, hrest, hcw, hbf, hcs)

def both.hold.nil(+rf: Fa.Flat, +blk: Fl.Block, +bs0: List<&2, Fl.Block>,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +c0: Nat, +cost0: Nat,
  hbw: Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hr0: BothBound(rf, senv, ke, m, r, Con{blk, bs0}, c0),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0)) ->
  BothBound(rf, senv, ke, m, r, bs, cost0):
  (hrw, hrt) = hr0
  (Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Flat.c(rf), senv, ke, m)), m, r)),
           Blocks.w(Flat.bs(rf)), Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0),
           bf, c0, cost0, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{7n}, Li.P{Li.V{2n}, Li.V{3n}}}}},
      Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.V{8n}}},
      Li.F{Li.P{Li.M{4n, Li.V{4n}}, Li.M{4n, Li.V{5n}}}, Li.M{4n, Li.V{6n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{6n}}, Li.P{Li.V{7n}, Li.V{8n}}}, (hrw, (hbw, (hcw0, {==})))),
   both.chain.top(blk, bs0, bs, Flat.bs(rf), bf, c0, cost0, hbt, hrt, hbf0, hc00))

def both.hold(cas: List<&2, Fl.Atom>, +v: Fl.Val, +op: Fl.Op, +n: Nat, +blk: Fl.Block, +bs0: List<&2, Fl.Block>,
  rest: Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hbw: Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  +hbt: Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hop: @+a0: Fl.Atom -> @+as: List<&2, Fl.Atom> -> {cas == Con{a0, as} : List<&2, Fl.Atom>} -> @+c: Fl.Code ->
    Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{op, c}, senv, ke, m)), m, r)),
       Nat.add(32n, Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)))),
  hr0: BothBound(rest(Fl.Atom.imm{v}, n), senv, ke, m, r, Con{blk, bs0}, c0),
  +hr1: BothBound(rest(Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, Con{blk, bs0}, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  +hcw1: Le(Nat.add(32n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  +hbf1: Le(bf, cost1), +hc11: Le(c1, cost1)) ->
  BothBound(Fa.Flat.hold(cas, v, op, n, rest), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cas ecnt hop:
    case Nil{} e0 _:
      %e0 : BothBound(rest(Fl.Atom.imm{v}, n), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      both.hold.nil(rest(Fl.Atom.imm{v}, n), blk, bs0, senv, ke, m, r, bs, bf, c0, cost0, hbw, hbt, hr0, hcw0, hbf0, hc00)
    case Con{+a0, +as} e1 ho:
      %e1 : BothBound(Fa.Flat.with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{op, c}), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      +hcw00 : Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1)), Nat.mul(4n, cost1)) =
        Li.le([bf, c1, cost1], [Li.F{Li.P{Li.C{32n}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}}, Li.M{4n, Li.V{2n}}}], Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.V{2n}}, (hcw1, {==}))
      flat.with.both2(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{op, c}, senv, ke, m, r, bs, cost1,
        +bs2 => +u2 => ec0 =>
          both.chain.stuck(blk, bs0, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, senv, ke, m, r, bs, bs2, u2, bf, c1, cost1, hbw, hbt,
            (%ec0 : BothBound(_, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, Con{blk, bs0}, c1); hr1), hcw00, hbf1, hc11),
        +c00 => +bs2 => +u2 => ec0 =>
          both.chain.step(Fl.Code.op{op, c00}, c00, blk, bs0, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, senv, ke, m, r, bs, bs2, u2, 32n, bf, c1, cost1,
            ho(a0, as, {==}, c00), hbw, hbt, (%ec0 : BothBound(_, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, Con{blk, bs0}, c1); hr1), hcw1, hbf1, hc11))

def both.clo.blk(rb: Fa.Flat, +o: Fa.Place, +q: Bool, +nb: Nat, +cas: List<&2, Fl.Atom>, +n: Nat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.fun{q}, nb, rb, bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  hcw1: Le(Nat.add(32n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  hbf1: Le(bf, cost1), hc11: Le(c1, cost1)) ->
  BothBound(Fa.Flat.block(rb, o, Fl.Way.fun{q}, nb, +f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, cas}, n, rest(bs2, u2))), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match rb hblk:
    case Fa.Flat{+cb, +bs0, +u0} hbl:
      +fn = Fa.Place.fn(o, u0)
      +blk : Fl.Block = Fl.Block{fn, Fl.Way.fun{q}, nb, cb}
      +bs1 : List<&2, Fl.Block> = Con{blk, bs0}
      +hblf = hbl(fn)
      +hbw = block.bound.w(fn, Fl.Way.fun{q}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      +hbt = block.bound.top(fn, Fl.Way.fun{q}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      both.hold(cas, Fl.Val.fun{fn, Fl.Val.nil{}}, Fl.Op.fun{fn, cas}, n, blk, bs0, rest(bs1, 1n+u0),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hbw, hbt,
        +a0 => +as => +ecas => +c =>
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a0), Sl.Atom.exps(senv, as)}}
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)
          +hes = K.and.i(True{}, Simple(Sl.Atom.exp(senv, a0)) && ExpsSimple(Sl.Atom.exps(senv, as)), {==},
                   K.and.i(Simple(Sl.Atom.exp(senv, a0)), ExpsSimple(Sl.Atom.exps(senv, as)), atom.simple(senv, a0, hs), atoms.simple(senv, as, hs)))
          +hle0 : Le(List.length(&2, Fl.Atom, as), 0n) = (%ecas : Le(List.length(&2, Fl.Atom, _), 1n); hle1)
          %Equal.sym(List<&2, Fl.Atom>, cas, Con{a0, as}, ecas) :
            Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{fn, _}, c}, senv, ke, m)), m, r)), Nat.add(32n, Out.w(sub)))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{fn, Con{a0, as}}, c}, senv, ke, m)),
            Nt.Ins.cell{Nt.Cell.fun{}, es, Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m))},
            gen.with.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.fun{fn, Con{a0, as}}), d => Sl.Op.ins(Fl.Op.fun{fn, Con{a0, as}}, senv, m, d))) :
            Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(32n, Out.w(sub)))
          Li.le([Out.w(Cd.Cell.put(Nt.Cell.fun{}, es, m, sub)), List.length(&2, Fl.Atom, as), Out.w(sub)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.P{Li.M{12n, Li.P{Li.C{2n}, Li.V{1n}}}, Li.V{2n}}}},
             Li.W{12n, Li.V{1n}, Li.C{0n}}], Li.V{0n}, Li.P{Li.C{32n}, Li.V{2n}}, ((%atom.exps.len(senv, as) :
                Le(Out.w(Cd.Cell.put(Nt.Cell.fun{}, es, m, sub)), Nat.add(8n, Nat.add(Nat.mul(12n, 2n+_), Out.w(sub))));
              cell.put.w(Nt.Cell.fun{}, es, m, sub, hes)), (hle0, {==}))),
        hr0(fn, bs1, 1n+u0), hr1(bs1, 1n+u0), hcw0, hbf0, hc00, hcw1, hbf1, hc11)

def both.clo(cp: Fa.Caps, +o: Fa.Place, +q: Bool, +n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, Caps.as(cp)) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.fun{q}, 1n+List.length(&2, Fl.Atom, Caps.as(cp)), body(Caps.env(cp), 1n+List.length(&2, Fl.Atom, Caps.as(cp))), bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  hcw1: Le(Nat.add(32n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  hbf1: Le(bf, cost1), hc11: Le(c1, cost1)) ->
  BothBound(Fa.Flat.clo(cp, o, q, n, body, rest), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cp ecnt hle1 hblk:
    case Fa.Caps{+cas, +cenv} e0 h1 hbl:
      both.clo.blk(body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, q, 1n+List.length(&2, Fl.Atom, cas), cas, n, rest,
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, e0, h1, hs, hbl, hr0, hr1, hcw0, hbf0, hc00, hcw1, hbf1, hc11)

def both.exp.blk(rb: Fa.Flat, +o: Fa.Place, +nb: Nat, +cas: List<&2, Fl.Atom>, +n: Nat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.exp{}, nb, rb, bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  hcw1: Le(Nat.add(32n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  hbf1: Le(bf, cost1), hc11: Le(c1, cost1)) ->
  BothBound(Fa.Flat.block(rb, o, Fl.Way.exp{}, nb, +f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, cas}, n, rest(bs2, u2))), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match rb hblk:
    case Fa.Flat{+cb, +bs0, +u0} hbl:
      +fn = Fa.Place.fn(o, u0)
      +blk : Fl.Block = Fl.Block{fn, Fl.Way.exp{}, nb, cb}
      +bs1 : List<&2, Fl.Block> = Con{blk, bs0}
      +hblf = hbl(fn)
      +hbw = block.bound.w(fn, Fl.Way.exp{}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      +hbt = block.bound.top(fn, Fl.Way.exp{}, nb, Fa.Flat{cb, bs0, u0}, bs, bf, hblf)
      both.hold(cas, Fl.Val.exp{fn, Fl.Val.nil{}}, Fl.Op.exp{fn, cas}, n, blk, bs0, rest(bs1, 1n+u0),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hbw, hbt,
        +a0 => +as => +ecas => +c =>
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a0), Sl.Atom.exps(senv, as)}}
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m)), 1n+m, r)
          +hes = K.and.i(True{}, Simple(Sl.Atom.exp(senv, a0)) && ExpsSimple(Sl.Atom.exps(senv, as)), {==},
                   K.and.i(Simple(Sl.Atom.exp(senv, a0)), ExpsSimple(Sl.Atom.exps(senv, as)), atom.simple(senv, a0, hs), atoms.simple(senv, as, hs)))
          +hle0 : Le(List.length(&2, Fl.Atom, as), 0n) = (%ecas : Le(List.length(&2, Fl.Atom, _), 1n); hle1)
          %Equal.sym(List<&2, Fl.Atom>, cas, Con{a0, as}, ecas) :
            Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.exp{fn, _}, c}, senv, ke, m)), m, r)), Nat.add(32n, Out.w(sub)))
          %Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.exp{fn, Con{a0, as}}, c}, senv, ke, m)),
            Nt.Ins.cell{Nt.Cell.exp{}, es, Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m))},
            gen.with.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.exp{fn, Con{a0, as}}), d => Sl.Op.ins(Fl.Op.exp{fn, Con{a0, as}}, senv, m, d))) :
            Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(32n, Out.w(sub)))
          Li.le([Out.w(Cd.Cell.put(Nt.Cell.exp{}, es, m, sub)), List.length(&2, Fl.Atom, as), Out.w(sub)], [Li.F{Li.V{0n}, Li.P{Li.C{8n}, Li.P{Li.M{12n, Li.P{Li.C{2n}, Li.V{1n}}}, Li.V{2n}}}},
             Li.W{12n, Li.V{1n}, Li.C{0n}}], Li.V{0n}, Li.P{Li.C{32n}, Li.V{2n}}, ((%atom.exps.len(senv, as) :
                Le(Out.w(Cd.Cell.put(Nt.Cell.exp{}, es, m, sub)), Nat.add(8n, Nat.add(Nat.mul(12n, 2n+_), Out.w(sub))));
              cell.put.w(Nt.Cell.exp{}, es, m, sub, hes)), (hle0, {==}))),
        hr0(fn, bs1, 1n+u0), hr1(bs1, 1n+u0), hcw0, hbf0, hc00, hcw1, hbf1, hc11)

def both.exp(cp: Fa.Caps, +o: Fa.Place, +n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, Caps.as(cp)) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> BlockBound(fn, Fl.Way.exp{}, List.length(&2, Fl.Atom, Caps.as(cp)), body(Caps.env(cp), List.length(&2, Fl.Atom, Caps.as(cp))), bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BothBound(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  hcw1: Le(Nat.add(32n, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  hbf1: Le(bf, cost1), hc11: Le(c1, cost1)) ->
  BothBound(Fa.Flat.exp(cp, o, n, body, rest), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match cp ecnt hle1 hblk:
    case Fa.Caps{+cas, +cenv} e0 h1 hbl:
      both.exp.blk(body(cenv, List.length(&2, Fl.Atom, cas)), o, List.length(&2, Fl.Atom, cas), cas, n, rest,
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, e0, h1, hs, hbl, hr0, hr1, hcw0, hbf0, hc00, hcw1, hbf1, hc11)

# BothBound for open / apart / split / test / mat / more / arm.gen
def open.cost.ge16(k: By.Know, +late: Bool, -costf: By.Know -> By.Know -> Bool -> Nat, +csub: Nat,
  ecsub: {costf(By.Know.loc(1n), By.Know.loc(1n), False{}) == csub : Nat},
  +a: Fl.Atom, hm: SymMatch(k, Fa.Sym.atom{a})) ->
  Le(Nat.add(16n, csub), By.Open.cost(k, 1n, 2n, late, costf)):
  match k hm:
    case By.Know.at{w} _:
      %Equal.sym(Nat, costf(By.Know.loc(1n), By.Know.loc(1n), False{}), csub, ecsub) :
        Le(Nat.add(16n, csub), Nat.add(16n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, w), _))))
      Li.le([By.Late(late, 1n, 2n), w, csub], Nil{}, Li.P{Li.C{16n}, Li.V{2n}}, Li.P{Li.C{16n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.V{2n}}}}, {==})
    case By.Know.lab{} _:
      %Equal.sym(Nat, costf(By.Know.loc(1n), By.Know.loc(1n), False{}), csub, ecsub) :
        Le(Nat.add(16n, csub), Nat.add(16n, Nat.add(By.Late(late, 1n, 2n), Nat.add(16n, _))))
      Li.le([By.Late(late, 1n, 2n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{1n}}, Li.P{Li.C{16n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.nil{} _:
      %Equal.sym(Nat, costf(By.Know.loc(1n), By.Know.loc(1n), False{}), csub, ecsub) :
        Le(Nat.add(16n, csub), Nat.add(16n, Nat.add(By.Late(late, 1n, 2n), Nat.add(16n, _))))
      Li.le([By.Late(late, 1n, 2n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{1n}}, Li.P{Li.C{16n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.imm{} _:
      %Equal.sym(Nat, costf(By.Know.loc(1n), By.Know.loc(1n), False{}), csub, ecsub) :
        Le(Nat.add(16n, csub), Nat.add(16n, Nat.add(By.Late(late, 1n, 2n), Nat.add(16n, _))))
      Li.le([By.Late(late, 1n, 2n), csub], Nil{}, Li.P{Li.C{16n}, Li.V{1n}}, Li.P{Li.C{16n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.V{1n}}}}, {==})
    case By.Know.list{k1, k2} e:
      Empty.absurd(Le(Nat.add(16n, csub), costf(k1, k2, late)), e)

def both.open(k: By.Know, s: Fa.Sym, +n: Nat, +late: Bool,
  body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat,
  -costf: By.Know -> By.Know -> Bool -> Nat,
  +csub: Nat, +oc: Nat,
  ecsub: {costf(By.Know.loc(1n), By.Know.loc(1n), False{}) == csub : Nat},
  +eoc: {By.Open.cost(k, 1n, 2n, late, costf) == oc : Nat},
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hm: SymMatch(k, s),
  hlist: @+k1: By.Know -> @+k2: By.Know -> @+s1: Fa.Sym -> @+s2: Fa.Sym ->
    SymMatch(k1, s1) -> SymMatch(k2, s2) -> BothBound(body(s1, s2, n), senv, ke, m, r, bs, costf(k1, k2, late)),
  +hatom: BothBound(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n),
    Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, bs, csub)) ->
  BothBound(Fa.Flat.open(s, n, body), senv, ke, m, r, bs, By.Open.cost(k, 1n, 2n, late, costf)):
  match k s eoc hm:
    case By.Know.list{+k1, +k2} Fa.Sym.list{_, +s1, +s2} _ Tuple{h1, h2}:
      hlist(k1, k2, s1, s2, h1, h2)
    case +k0 Fa.Sym.atom{+a} eoc0 hm0:
      +h16 : Le(Nat.add(16n, csub), oc) =
        (%eoc0 : Le(Nat.add(16n, csub), _); open.cost.ge16(k0, late, costf, csub, ecsub, a, hm0))
      +se2 = Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)
      +ea = Sl.Atom.exp(senv, a)
      +hea = K.and.i(Simple(ea), True{}, atom.simple(senv, a, hs), {==})
      %Equal.sym(Nat, By.Open.cost(k0, 1n, 2n, late, costf), oc, eoc0) :
        BothBound(Fa.Flat.with(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}), senv, ke, m, r, bs, _)
      flat.with.both2(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, senv, ke, m, r, bs, oc,
        +bs2 => +u2 => ec0 =>
          both.stuck.from(se2, ke, 2n+m, senv, ke, m, r, bs, bs2, u2, csub, oc, (%ec0 : BothBound(_, se2, ke, 2n+m, r, bs, csub); hatom),
            Li.le([csub, oc], [Li.F{Li.P{Li.C{16n}, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (h16, {==}))),
        +c0 => +bs2 => +u2 => ec0 =>
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m)), 2n+m, r)
          +o1 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub)
          +o2 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o1)
          +hstep : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), m, r)), Nat.add(30n, Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)),
               Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))}},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), 0n, d => Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], d}})) :
              Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(30n, Out.w(sub)));
             Li.le([Out.w(o2), Out.w(o1), Out.w(sub)], [Li.F{Li.V{0n}, Li.P{Li.C{15n}, Li.V{1n}}},
                Li.F{Li.V{1n}, Li.P{Li.C{15n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{30n}, Li.V{2n}}, (call.put.w([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o1, hea),
                (call.put.w([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub, hea), {==}))))
          both.step(Fl.Code.open{a, c0}, c0, senv, se2, ke, m, 2n+m, r, bs, bs2, u2, 30n, csub, oc, hstep,
            (%ec0 : BothBound(_, se2, ke, 2n+m, r, bs, csub); hatom),
            Li.le([csub, oc], [Li.W{4n, Li.P{Li.C{16n}, Li.V{0n}}, Li.V{1n}}], Li.P{Li.C{30n}, Li.M{4n, Li.V{0n}}}, Li.M{4n, Li.V{1n}}, (h16, {==})),
            Li.le([csub, oc], [Li.F{Li.P{Li.C{16n}, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (h16, {==}))))
    case By.Know.at{+w} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(BothBound(Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.at{w}, 1n, 2n, late, costf)), e)
    case By.Know.lab{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(BothBound(Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.lab{}, 1n, 2n, late, costf)), e)
    case By.Know.nil{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(BothBound(Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.nil{}, 1n, 2n, late, costf)), e)
    case By.Know.imm{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(BothBound(Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.imm{}, 1n, 2n, late, costf)), e)

def both.apart(x: Fl.Atom, +bs: List<&2, Fl.Block>, +u: Nat, body: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat, hc2: Le(2n, cost),
  hloc: @+i: Nat -> {x == Fl.Atom.loc{i} : Fl.Atom} -> BothBound(body(Unit{}), senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.apart(x, bs, u, body), senv, ke, m, r, bs, cost):
  match x hloc:
    case Fl.Atom.loc{+i} hl:
      hl(i, {==})
    case Fl.Atom.imm{_} _:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)

def both.if.w(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat, +wb: Nat,
  +hx: {Simple(x) == True{} : Bool},
  ha: Le(Nat.add(Out.w(Cd.Ins.code(a, m, Cd.Ins.code(b, m, r))), Blocks.w(bs1)), Nat.add(wa, Nat.add(Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs)))),
  hb: Le(Nat.add(Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs2)), Nat.add(wb, Nat.add(Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, b}, m, r)), Blocks.w(bs2)), Nat.add(Nat.add(22n, Nat.add(wa, wb)), Nat.add(Out.w(r), Blocks.w(bs)))):
  +u = Cd.Exp.next(x, True{}, m)
  +ok = Cd.Exp.ok2(x, True{}, m)
  +m_out = Cd.Ins.code(b, m, r)
  +h_out = Cd.Ins.code(a, m, m_out)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, m, qy), qy, simple.need.true(x, m, qy, hx)) :
    Le(Nat.add(Out.w(_), Blocks.w(bs2)), Nat.add(Nat.add(22n, Nat.add(wa, wb)), Nat.add(Out.w(r), Blocks.w(bs))))
  Li.le([Out.w(qy), Out.w(st), Out.w(h_out), Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), wa, wb, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
     Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
     Li.F{Li.P{Li.V{2n}, Li.V{5n}}, Li.P{Li.V{6n}, Li.P{Li.V{3n}, Li.V{9n}}}},
     Li.F{Li.P{Li.V{3n}, Li.V{4n}}, Li.P{Li.V{7n}, Li.P{Li.V{8n}, Li.V{5n}}}}], Li.P{Li.V{0n}, Li.V{4n}}, Li.P{Li.P{Li.C{22n}, Li.P{Li.V{6n}, Li.V{7n}}}, Li.P{Li.V{8n}, Li.V{9n}}}, (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
     (test.steps.w.le(o, Cd.Exp.ref(x, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
      (ha, (hb, {==})))))

def both.if.stuck.w(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat,
  +hx: {Simple(x) == True{} : Bool},
  ha: Le(Nat.add(Out.w(Cd.Ins.code(a, m, Cd.Ins.code(Sl.Ins.stuck(), m, r))), Blocks.w(bs2)), Nat.add(wa, Nat.add(Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs))))) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2)), Nat.add(Nat.add(28n, wa), Nat.add(Out.w(r), Blocks.w(bs)))):
  +m_out = Cd.Ins.code(Sl.Ins.stuck(), m, r)
  Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2), wa, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{22n}, Li.P{Li.V{2n}, Li.C{6n}}}, Li.P{Li.V{3n}, Li.V{4n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{28n}, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{4n}}}, (both.if.w(o, x, a, Sl.Ins.stuck(), m, r, bs, bs2, bs2, wa, 6n, hx, ha,
       Li.le([Out.w(m_out), Blocks.w(bs2), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{2n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{6n}, Li.P{Li.V{2n}, Li.V{1n}}}, (ins.stuck.w(m, r), {==}))), {==}))

def both.split.go(st: Bool, +q: Bool, +x: Fl.Atom, +c0: Fl.Code, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hif_w: Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), Gen.c(Sl.Code.gen(c0, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m)), Sl.Ins.stuck()}, 1n+m, r)), Blocks.w(bs2)),
            Nat.add(Nat.add(28n, Nat.mul(4n, csub)), Nat.add(Out.w(r), Blocks.w(bs)))),
  ht_out: Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  hcw: Le(Nat.add(89n, Nat.mul(4n, csub)), Nat.mul(4n, cost))) ->
  BothBound(Fa.Flat{Fa.Split.code.if(st, q, x, c0), bs2, u2}, senv, ke, m, r, bs, cost):
  match st:
    case True{}:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +hw : Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs)))) =
        (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), Nt.Ins.let{ex, if_ins},
           gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), 0n, c3 => Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c3, Sl.Ins.stuck()}})) :
          Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
         Li.le([Out.w(Cd.Exp.put(ex, m, m, o_if)), Out.w(o_if), Blocks.w(bs2), csub, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
            Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.P{Li.C{28n}, Li.M{4n, Li.V{3n}}}, Li.P{Li.V{5n}, Li.V{6n}}}},
            Li.F{Li.P{Li.C{89n}, Li.M{4n, Li.V{3n}}}, Li.M{4n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{6n}}}, (simple.put.w(ex, m, m, o_if, hex), (hif_w, (hcw, {==})))))
      (hw, ht_out)
    case False{}:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +hw : Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs)))) =
        (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), Sl.Ins.pair(ex, if_ins),
           gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Split.room(), c3 => Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c3, Sl.Ins.stuck()}))) :
          Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
         Li.le([Out.w(Cd.Ins.code(Sl.Ins.pair(ex, if_ins), m, r)), Out.w(o_if), Blocks.w(bs2), csub, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{61n}, Li.V{1n}}},
            Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.P{Li.C{28n}, Li.M{4n, Li.V{3n}}}, Li.P{Li.V{5n}, Li.V{6n}}}},
            Li.F{Li.P{Li.C{89n}, Li.M{4n, Li.V{3n}}}, Li.M{4n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{6n}}}, (ins.fix1.w(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), if_ins, m, r, hex, hex), (hif_w, (hcw, {==})))))
      (hw, ht_out)

def both.split.if(+st: Bool, +q: Bool, +x: Fl.Atom, +c0: Fl.Code, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hsub: @+q0: Cd.Out -> BothBound(Fa.Flat{c0, bs2, u2}, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m, q0, bs, csub),
  hcw: Le(Nat.add(89n, Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hct: Le(csub, cost)) ->
  BothBound(Fa.Flat{Fa.Split.code.if(st, q, x, c0), bs2, u2}, senv, ke, m, r, bs, cost):
  +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
  +sub_ins = Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
  +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
  +o_if = Cd.Ins.code(if_ins, 1n+m, r)
  +h0 : BothBound(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub) = hsub(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r))
  +hrw = both.bound.w(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, h0)
  +hrt = both.bound.top(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, h0)
  +hif_w : Le(Nat.add(Out.w(o_if), Blocks.w(bs2)), Nat.add(Nat.add(28n, Nat.mul(4n, csub)), Nat.add(Out.w(r), Blocks.w(bs)))) =
    both.if.stuck.w(Sl.Test.first(q), Nt.Exp.loc{m}, sub_ins, 1n+m, r, bs, bs2, Nat.mul(4n, csub), {==}, hrw)
  +ht_out : Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))) =
    K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), hrt,
      max.mono(Nat.add(csub, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
        Li.le([csub, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hct, {==})),
        K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))
  both.split.go(st, q, x, c0, bs2, u2, senv, ke, m, r, bs, csub, cost, hs, hif_w, ht_out, hcw)

def both.test.if(ok: Bool, +bs: List<&2, Fl.Block>, +u: Nat, r1: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat, hc2: Le(2n, cost), +hle: Le(csub, cost),
  ht: BothBound(r1(Unit{}), senv, ke, m, r, bs, csub)) ->
  BothBound(Fa.Flat.if(ok, r1, z => Fa.Flat.stuck(bs, u)), senv, ke, m, r, bs, cost):
  match ok:
    case True{}:
      both.up(r1(Unit{}), senv, ke, m, r, bs, csub, cost, ht, hle)
    case False{}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)

def both.test(x: Fl.Atom, ok: Fl.Val -> Bool, +bs: List<&2, Fl.Block>, +u: Nat, r1: Unit -> Fa.Flat, f: Fl.Code -> Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  hc2: Le(2n, cost), +hle: Le(csub, cost),
  hsub: BothBound(r1(Unit{}), senv, ke, m, r, bs, csub),
  hwrap: @+c0: Fl.Code -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {r1(Unit{}) == Fa.Flat{c0, bs2, u2} : Fa.Flat} ->
    BothBound(Fa.Flat{f(c0), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  BothBound(Fa.Flat.test(x, ok, bs, u, r1, f), senv, ke, m, r, bs, cost):
  match x hwrap:
    case Fl.Atom.loc{+i} hw:
      flat.with.both(r1(Unit{}), f, senv, ke, m, r, bs, csub, cost, hsub, hle, hw)
    case Fl.Atom.imm{+v} _:
      both.test.if(ok(v), bs, u, r1, senv, ke, m, r, csub, cost, hc2, hle, hsub)

def both.if2.up(ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat, +cost: Nat,
  h1: BothBound(r1(Unit{}), senv, ke, m, r, bs, c1),
  h2: BothBound(r2(Unit{}), senv, ke, m, r, bs, c2),
  +hle1: Le(c1, cost), +hle2: Le(c2, cost)) ->
  BothBound(Fa.Flat.if(ok, r1, r2), senv, ke, m, r, bs, cost):
  match ok:
    case True{}:
      both.up(r1(Unit{}), senv, ke, m, r, bs, c1, cost, h1, hle1)
    case False{}:
      both.up(r2(Unit{}), senv, ke, m, r, bs, c2, cost, h2, hle2)

def both.if2(ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat,
  h1: BothBound(r1(Unit{}), senv, ke, m, r, bs, c1),
  h2: BothBound(r2(Unit{}), senv, ke, m, r, bs, c2)) ->
  BothBound(Fa.Flat.if(ok, r1, r2), senv, ke, m, r, bs, Nat.max(c1, c2)):
  match ok:
    case True{}:
      both.up(r1(Unit{}), senv, ke, m, r, bs, c1, Nat.max(c1, c2), h1, As.max.l(c1, c2))
    case False{}:
      both.up(r2(Unit{}), senv, ke, m, r, bs, c2, Nat.max(c1, c2), h2, As.max.r(c1, c2))

def both.or.top(+bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  ht1: Le(Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(ch, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
  ht2: Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cm, 5256n), Nat.mul(16n, Blocks.top0(bs1)))),
  hch: Le(ch, cost), hcm: Le(cm, cost)) ->
  Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))):
  K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(cm, 5256n), Nat.mul(16n, Blocks.top0(bs1))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht2,
    As.max.le(Nat.add(cm, 5256n), Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
      K.le.trans(Nat.add(cm, 5256n), Nat.add(cost, 5256n), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))),
        Li.le([cm, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hcm, {==})),
        As.max.l(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
      K.le.trans(Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(ch, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht1,
        max.mono(Nat.add(ch, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
          Li.le([ch, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hch, {==})),
          K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))))

def both.mat.both(+x: Fl.Atom, +j: List<&2, Word(8n)>, rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm),
  hcw: Le(Nat.add(50n, Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.mul(4n, cost)),
  +hsum: Le(Nat.add(ch, cm), cost)) ->
  BothBound(Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{x, j, c1, c2}), senv, ke, m, r, bs, cost):
  +hch : Le(ch, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{1n}, Li.V{2n}, (hsum, {==}))
  flat.or.both(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{x, j, c1, c2}, senv, m, senv, m, senv, ke, m, r, bs, ch, cm, cost,
    hh, hm, hsum,
    +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => _ => _ => h1f => h2f =>
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +inner : Nt.Ins = Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), c2i, Sl.Ins.stuck()}
      +h1 : BothBound(Fa.Flat{c1, bs1, u1}, senv, ke, m, Cd.Ins.code(inner, m, r), bs, ch) = h1f(Cd.Ins.code(inner, m, r))
      +h2 : BothBound(Fa.Flat{c2, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs1, cm) = h2f(Cd.Ins.code(Sl.Ins.stuck(), m, r))
      +hw1 = both.bound.w(Fa.Flat{c1, bs1, u1}, senv, ke, m, Cd.Ins.code(inner, m, r), bs, ch, h1)
      +ht1 = both.bound.top(Fa.Flat{c1, bs1, u1}, senv, ke, m, Cd.Ins.code(inner, m, r), bs, ch, h1)
      +hw2 = both.bound.w(Fa.Flat{c2, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs1, cm, h2)
      +ht2 = both.bound.top(Fa.Flat{c2, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs1, cm, h2)
      +hinner : Le(Nat.add(Out.w(Cd.Ins.code(inner, m, r)), Blocks.w(bs2)), Nat.add(Nat.add(28n, Nat.mul(4n, cm)), Nat.add(Out.w(r), Blocks.w(bs1)))) =
        both.if.stuck.w(Nt.Test.is_lab{}, ex, c2i, m, r, bs1, bs2, Nat.mul(4n, cm), hex, hw2)
      +houter : Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner}, m, r)), Blocks.w(bs2)),
                   Nat.add(Nat.add(22n, Nat.add(Nat.mul(4n, ch), Nat.add(28n, Nat.mul(4n, cm)))), Nat.add(Out.w(r), Blocks.w(bs)))) =
        both.if.w(Nt.Test.lab{j}, ex, c1i, inner, m, r, bs, bs1, bs2, Nat.mul(4n, ch), Nat.add(28n, Nat.mul(4n, cm)), hex, hw1, hinner)
      (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.mat{x, j, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner},
         gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), a, Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), b, Sl.Ins.stuck()}})) :
        Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
       Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner}, m, r)), Blocks.w(bs2), ch, cm, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{2n}}, Li.P{Li.C{28n}, Li.M{4n, Li.V{3n}}}}}, Li.P{Li.V{5n}, Li.V{6n}}}},
          Li.F{Li.P{Li.C{50n}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{4n, Li.V{3n}}}}, Li.M{4n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{6n}}}, (houter, (hcw, {==}))),
       both.or.top(bs, bs1, bs2, ch, cm, cost, ht1, ht2, hch, hcm)))

def both.mat.imm(v: Fl.Val, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat, +cost: Nat, hc2: Le(2n, cost),
  hh: BothBound(rh(Unit{}), senv, ke, m, r, bs, ch),
  hm: BothBound(rm(bs, u), senv, ke, m, r, bs, cm),
  +hleh: Le(ch, cost), +hlem: Le(cm, cost)) ->
  BothBound(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fl.Atom.imm{v}, j, c1, c2})), senv, ke, m, r, bs, cost):
  match v:
    case Fl.Val.lab{+j0}:
      both.if2.up(Sd.Name.is_eq(j0, j), rh, z => rm(bs, u), senv, ke, m, r, bs, ch, cm, cost, hh, hm, hleh, hlem)
    case Fl.Val.rfl{}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.opq{}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.nil{}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.nat{_}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.word{_, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.u32{_}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.tup{_, _, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.con{_, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.ctor{_, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.fun{_, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.exp{_, _}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)
    case Fl.Val.odd{_}:
      both.stuck(senv, ke, m, r, bs, u, cost, hc2)

def both.mat.cls(c: SymClass, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.mat(Fa.Sym.at(SymClass.s(c)), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(SymClass.s(c)), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(SymClass.k(c), 1n, 2n, late, ch, cm)):
  match c:
    case SymClass.lab{+j0}:
      both.if2(Sd.Name.is_eq(j0, j), rh, z => rm(bs, u), senv, ke, m, r, bs, ch, cm, hh(r), hm(bs, u, r))
    case SymClass.at{+w, +loc, _}:
      +cost = Nat.add(25n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, w), Nat.add(ch, cm))))
      both.mat.both(Fl.Atom.loc{loc}, j, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.le([By.Late(late, 1n, 2n), w, ch, cm], Nil{}, Li.P{Li.C{50n}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{4n, Li.V{3n}}}}, Li.M{4n, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.P{Li.V{2n}, Li.V{3n}}}}}}, {==}),
        Li.le([By.Late(late, 1n, 2n), w, ch, cm], Nil{}, Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.M{2n, Li.V{1n}}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}))
    case SymClass.list{_, _, +loc, _, _, _, _}:
      +cost = Nat.add(25n, Nat.add(By.Late(late, 1n, 2n), Nat.add(4n, Nat.add(ch, cm))))
      both.mat.both(Fl.Atom.loc{loc}, j, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.P{Li.C{50n}, Li.P{Li.M{4n, Li.V{1n}}, Li.M{4n, Li.V{2n}}}}, Li.M{4n, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{4n}, Li.P{Li.V{1n}, Li.V{2n}}}}}}, {==}),
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{4n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}))
    case SymClass.nil{}:
      both.stuck(senv, ke, m, r, bs, u, Nat.add(25n, Nat.add(By.Late(late, 1n, 2n), Nat.add(16n, Nat.add(ch, cm)))),
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.C{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}))
    case SymClass.imm{+v}:
      +cost = Nat.add(25n, Nat.add(By.Late(late, 1n, 2n), Nat.add(16n, Nat.add(ch, cm))))
      both.mat.imm(v, j, bs, u, rh, rm, senv, ke, m, r, ch, cm, cost,
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.C{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}),
        hh(r), hm(bs, u, r),
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.V{1n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}),
        Li.le([By.Late(late, 1n, 2n), ch, cm], Nil{}, Li.V{2n}, Li.P{Li.C{25n}, Li.P{Li.V{0n}, Li.P{Li.C{16n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}))

def both.mat.go(+kv: By.Know, +s: Fa.Sym, se: SymEq(kv, s), +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(kv, 1n, 2n, late, ch, cm)):
  (+c, (ek, es)) = se
  %Equal.sym(By.Know, kv, SymClass.k(c), ek) : BothBound(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(_, 1n, 2n, late, ch, cm))
  %Equal.sym(Fa.Sym, s, SymClass.s(c), es) : BothBound(Fa.Flat.mat(Fa.Sym.at(_), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(_), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(SymClass.k(c), 1n, 2n, late, ch, cm))
  both.mat.cls(c, j, bs, u, late, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def both.mat(+kv: By.Know, +s: Fa.Sym, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hmatch: SymMatch(kv, s),
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(kv, 1n, 2n, late, ch, cm)):
  both.mat.go(kv, s, sym.classify(kv, s, hmatch), j, bs, u, late, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def both.more.both(+x: Fl.Atom, rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm),
  hcw: Le(Nat.add(22n, Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.mul(4n, cost)),
  +hsum: Le(Nat.add(ch, cm), cost)) ->
  BothBound(Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{x, c1, c2}), senv, ke, m, r, bs, cost):
  +hch : Le(ch, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{1n}, Li.V{2n}, (hsum, {==}))
  flat.or.both(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{x, c1, c2}, senv, m, senv, m, senv, ke, m, r, bs, ch, cm, cost,
    hh, hm, hsum,
    +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => _ => _ => h1f => h2f =>
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +u = Cd.Exp.next(ex, True{}, m)
      +ok = Cd.Exp.ok2(ex, True{}, m)
      +m_out = Cd.Ins.code(c1i, m, r)
      +h_out = Cd.Ins.code(c2i, m, m_out)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.nil{}, Cd.Exp.ref(ex, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
      +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
      +h1 : BothBound(Fa.Flat{c1, bs1, u1}, senv, ke, m, r, bs, ch) = h1f(r)
      +h2 : BothBound(Fa.Flat{c2, bs2, u2}, senv, ke, m, m_out, bs1, cm) = h2f(m_out)
      +hw1 = both.bound.w(Fa.Flat{c1, bs1, u1}, senv, ke, m, r, bs, ch, h1)
      +ht1 = both.bound.top(Fa.Flat{c1, bs1, u1}, senv, ke, m, r, bs, ch, h1)
      +hw2 = both.bound.w(Fa.Flat{c2, bs2, u2}, senv, ke, m, m_out, bs1, cm, h2)
      +ht2 = both.bound.top(Fa.Flat{c2, bs2, u2}, senv, ke, m, m_out, bs1, cm, h2)
      +hif : Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i}, m, r)), Blocks.w(bs2)),
                Nat.add(Nat.add(22n, Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.add(Out.w(r), Blocks.w(bs)))) =
        (%Equal.sym(Cd.Out, Cd.Exp.need(ex, True{}, m, qy), qy, simple.need.true(ex, m, qy, hex)) :
          Le(Nat.add(Out.w(_), Blocks.w(bs2)), Nat.add(Nat.add(22n, Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.add(Out.w(r), Blocks.w(bs))));
         Li.le([Out.w(qy), Out.w(st), Out.w(h_out), Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), ch, cm, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{1n}}},
            Li.F{Li.V{1n}, Li.P{Li.C{16n}, Li.V{2n}}},
            Li.F{Li.P{Li.V{2n}, Li.V{4n}}, Li.P{Li.M{4n, Li.V{7n}}, Li.P{Li.V{3n}, Li.V{5n}}}},
            Li.F{Li.P{Li.V{3n}, Li.V{5n}}, Li.P{Li.M{4n, Li.V{6n}}, Li.P{Li.V{8n}, Li.V{9n}}}}], Li.P{Li.V{0n}, Li.V{4n}}, Li.P{Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{6n}}, Li.M{4n, Li.V{7n}}}}, Li.P{Li.V{8n}, Li.V{9n}}}, (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
            (test.steps.w.le(Nt.Test.nil{}, Cd.Exp.ref(ex, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
             (hw2, (hw1, {==}))))))
      (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.more{x, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i},
         gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), b, a})) :
        Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
       Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i}, m, r)), Blocks.w(bs2), ch, cm, cost, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{4n, Li.V{3n}}}}, Li.P{Li.V{5n}, Li.V{6n}}}},
          Li.F{Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{4n, Li.V{3n}}}}, Li.M{4n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{6n}}}, (hif, (hcw, {==}))),
       both.or.top(bs, bs1, bs2, ch, cm, cost, ht1, ht2, hch, hcm)))

def both.more.imm(v: Fl.Val, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm),
  hcw: Le(Nat.add(22n, Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.mul(4n, cost)),
  hsum: Le(Nat.add(ch, cm), cost)) ->
  BothBound(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fl.Atom.imm{v}, c1, c2})), senv, ke, m, r, bs, cost):
  match v:
    case Fl.Val.nil{}:
      +hcm : Le(cm, cost) = Li.le([ch, cm, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{1n}, Li.V{2n}, (hsum, {==}))
      both.up(rm(bs, u), senv, ke, m, r, bs, cm, cost, hm(bs, u, r), hcm)
    case Fl.Val.lab{j}:
      both.more.both(Fl.Atom.imm{Fl.Val.lab{j}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.rfl{}:
      both.more.both(Fl.Atom.imm{Fl.Val.rfl{}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.opq{}:
      both.more.both(Fl.Atom.imm{Fl.Val.opq{}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.nat{k}:
      both.more.both(Fl.Atom.imm{Fl.Val.nat{k}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.word{n0, w}:
      both.more.both(Fl.Atom.imm{Fl.Val.word{n0, w}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.u32{w}:
      both.more.both(Fl.Atom.imm{Fl.Val.u32{w}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.tup{q, a, b}:
      both.more.both(Fl.Atom.imm{Fl.Val.tup{q, a, b}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.con{a, b}:
      both.more.both(Fl.Atom.imm{Fl.Val.con{a, b}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.ctor{k, vs}:
      both.more.both(Fl.Atom.imm{Fl.Val.ctor{k, vs}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.fun{f, vs}:
      both.more.both(Fl.Atom.imm{Fl.Val.fun{f, vs}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.exp{f, vs}:
      both.more.both(Fl.Atom.imm{Fl.Val.exp{f, vs}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)
    case Fl.Val.odd{k}:
      both.more.both(Fl.Atom.imm{Fl.Val.odd{k}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm, hcw, hsum)

def both.more.cls(c: SymClass, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.more(SymClass.s(c), rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(SymClass.s(c)), c1, c2})), senv, ke, m, r, bs, By.More.cost(SymClass.k(c), 1n, ch, cm)):
  match c:
    case SymClass.list{_, _, _, _, _, _, _}:
      hh(r)
    case SymClass.nil{}:
      hm(bs, u, r)
    case SymClass.at{+w, +loc, _}:
      +cost = Nat.add(13n, Nat.add(w, Nat.add(ch, cm)))
      both.more.both(Fl.Atom.loc{loc}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.le([w, ch, cm], Nil{}, Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{1n}}, Li.M{4n, Li.V{2n}}}}, Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}),
        Li.le([w, ch, cm], Nil{}, Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==}))
    case SymClass.lab{+j0}:
      +cost = Nat.add(13n, Nat.add(8n, Nat.add(ch, cm)))
      both.more.both(Fl.Atom.imm{Fl.Val.lab{j0}}, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.le([ch, cm], Nil{}, Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}}, Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.V{1n}}}}}, {==}),
        Li.le([ch, cm], Nil{}, Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{13n}, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.V{1n}}}}, {==}))
    case SymClass.imm{+v}:
      +cost = Nat.add(13n, Nat.add(8n, Nat.add(ch, cm)))
      both.more.imm(v, bs, u, rh, rm, senv, ke, m, r, ch, cm, cost, hs, hh, hm,
        Li.le([ch, cm], Nil{}, Li.P{Li.C{22n}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}}, Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.V{1n}}}}}, {==}),
        Li.le([ch, cm], Nil{}, Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{13n}, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.V{1n}}}}, {==}))

def both.more.go(+kv: By.Know, +s: Fa.Sym, se: SymEq(kv, s), +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})), senv, ke, m, r, bs, By.More.cost(kv, 1n, ch, cm)):
  (+c, (ek, es)) = se
  %Equal.sym(By.Know, kv, SymClass.k(c), ek) : BothBound(Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})), senv, ke, m, r, bs, By.More.cost(_, 1n, ch, cm))
  %Equal.sym(Fa.Sym, s, SymClass.s(c), es) : BothBound(Fa.Flat.more(_, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(_), c1, c2})), senv, ke, m, r, bs, By.More.cost(SymClass.k(c), 1n, ch, cm))
  both.more.cls(c, bs, u, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def both.more(+kv: By.Know, +s: Fa.Sym, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hmatch: SymMatch(kv, s),
  hh: @+q: Cd.Out -> BothBound(rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> BothBound(rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  BothBound(Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})), senv, ke, m, r, bs, By.More.cost(kv, 1n, ch, cm)):
  both.more.go(kv, s, sym.classify(kv, s, hmatch), bs, u, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

# BothBound for Arm.gen & Arm.ins
def both.arm.gen.let(+nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +se1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +ch: Nat,
  +hs1: {ExpsSimple(Env.es(se1)) == True{} : Bool},
  +hn1: {Env.n(se1) == 1n+n : Nat},
  hsub: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out -> {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, m2)), m2, q)), Blocks.w(bs1)), Nat.add(Nat.mul(4n, ch), Nat.add(Out.w(q), Blocks.w(bs)))),
  +q: Cd.Out) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), 1n+m, q)), Blocks.w(bs1)),
     Nat.add(Nat.add(80n, Nat.add(Nat.mul(4n, By.Lets.cost(nr, 1n)), Nat.mul(4n, ch))), Nat.add(Out.w(q), Blocks.w(bs)))):
  +es = Sl.Exp.locs(nr, 1n+m, Nil{})
  +se2 = Sl.Env.with(es, se1)
  +hs2 = env.with.simple(es, se1, exp.locs.simple(nr, 1n+m, Nil{}, {==}), hs1)
  +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
    Equal.trans(Nat, Env.n(se2), Nat.add(List.length(&2, Nt.Exp, es), Env.n(se1)), Nat.add(nr, 1n+n),
      env.with.n(es, se1),
      Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, es), Env.n(se1)), Nat.add(nr, Env.n(se1)), Nat.add(nr, 1n+n),
        Equal.cong(Nat, Nat, z => Nat.add(z, Env.n(se1)), List.length(&2, Nt.Exp, es), nr,
          Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(nr, 0n), nr, exp.locs.len(nr, 1n+m, Nil{}), K.add.zero(nr))),
        Equal.cong(Nat, Nat, z => Nat.add(nr, z), Env.n(se1), 1n+n, hn1)))
  +sub_ins = Gen.c(Sl.Code.gen(c1, se2, ke, Nat.add(nr, 1n+m)))
  +sub = Cd.Ins.code(sub_ins, Nat.add(nr, 1n+m), q)
  %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
    Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins),
    gen.with.c(Sl.Code.gen(c1, se2, ke, Nat.add(nr, 1n+m)), 0n, c => Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, c))) :
    Le(Nat.add(Out.w(Cd.Ins.code(_, 1n+m, q)), Blocks.w(bs1)), Nat.add(Nat.add(80n, Nat.add(Nat.mul(4n, By.Lets.cost(nr, 1n)), Nat.mul(4n, ch))), Nat.add(Out.w(q), Blocks.w(bs))))
  Li.le([Out.w(Cd.Ins.code(Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins), 1n+m, q)), Out.w(sub), Blocks.w(bs1), nr, By.Lets.cost(nr, 1n), ch, Out.w(q), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.M{36n, Li.V{3n}}, Li.V{1n}}},
     Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{6n}, Li.V{7n}}}},
     Li.F{Li.M{36n, Li.V{3n}}, Li.M{4n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.P{Li.C{80n}, Li.P{Li.M{4n, Li.V{4n}}, Li.M{4n, Li.V{5n}}}}, Li.P{Li.V{6n}, Li.V{7n}}}, (ins.fields.w(nr, j, m, 0n, sub_ins, 1n+m, q), (hsub(se2, Nat.add(nr, 1n+m), q, hs2, hn2), (lets.cost.r1(nr), {==}))))

def both.arm.gen(t: Sl.Tree, +sp: Nt.Special, +nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +se1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +ch: Nat,
  et: {Sl.Tree.of(j, nr) == t : Sl.Tree},
  +esp: {Nt.Special.of(j) == sp : Nt.Special},
  +hs1: {ExpsSimple(Env.es(se1)) == True{} : Bool},
  +hn1: {Env.n(se1) == 1n+n : Nat},
  +hlt: {Nat.is_lt(nr, 16n) == True{} : Bool},
  hsub: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out -> {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, m2)), m2, q)), Blocks.w(bs1)), Nat.add(Nat.mul(4n, ch), Nat.add(Out.w(q), Blocks.w(bs)))),
  +q: Cd.Out) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Arm.gen(Sl.Fields.of(sp), t, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), 1n+m, q)), Blocks.w(bs1)),
     Nat.add(Nat.add(80n, Nat.add(Nat.mul(4n, By.Fields.cost(sp, nr, 1n)), Nat.mul(4n, ch))), Nat.add(Out.w(q), Blocks.w(bs)))):
  match t sp et:
    case Sl.Tree.node{} _ et0:
      +se2 = Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1)
      +hs2 = env.with.simple([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1, {==}, hs1)
      +enr : {nr == 2n : Nat} = K.p2.fst({nr == 2n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j))), tree.of.node(j, nr, et0))
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 2n, enr) : {Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Env.n(se2), 2n+Env.n(se1), 2n+(1n+n), env.with.n([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1), Equal.cong(Nat, Nat, z => 2n+z, Env.n(se1), 1n+n, hn1)))
      +sub_ins = Gen.c(Sl.Code.gen(c1, se2, ke, 3n+m))
      +sub = Cd.Ins.code(sub_ins, 3n+m, q)
      +o2 = Cd.Exp.put(Sl.Exp.half(m, False{}), 2n+m, 2n+m, sub)
      +o1 = Cd.Exp.put(Sl.Exp.half(m, True{}), 1n+m, 1n+m, o2)
      %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.of(sp), Sl.Tree.node{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), sub_ins}},
        arm.gen.node.c(Sl.Fields.of(sp), nr, j, m, se1, ke, c1)) :
        Le(Nat.add(Out.w(Cd.Ins.code(_, 1n+m, q)), Blocks.w(bs1)), Nat.add(Nat.add(80n, Nat.add(Nat.mul(4n, By.Fields.cost(sp, nr, 1n)), Nat.mul(4n, ch))), Nat.add(Out.w(q), Blocks.w(bs))))
      Li.le([Out.w(o1), Out.w(o2), Out.w(sub), Blocks.w(bs1), By.Fields.cost(sp, nr, 1n), ch, Out.w(q), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{40n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.P{Li.C{40n}, Li.V{2n}}},
         Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.P{Li.M{4n, Li.V{5n}}, Li.P{Li.V{6n}, Li.V{7n}}}}], Li.P{Li.V{0n}, Li.V{3n}}, Li.P{Li.P{Li.C{80n}, Li.P{Li.M{4n, Li.V{4n}}, Li.M{4n, Li.V{5n}}}}, Li.P{Li.V{6n}, Li.V{7n}}}, (exp.half.put.w(m, True{}, 1n+m, o2), (exp.half.put.w(m, False{}, 2n+m, sub), (hsub(se2, 3n+m, q, hs2, hn2), {==}))))
    case Sl.Tree.leaf{} _ et0:
      +se2 = Sl.Env.snoc(se1, Nt.Exp.loc{1n+m})
      +hs2 = env.snoc.simple(se1, Nt.Exp.loc{1n+m}, hs1, {==})
      +enr : {nr == 1n : Nat} = K.p2.fst({nr == 1n : Nat}, Le(1000n, By.Tree.cost(Sl.Tree.named(j))), tree.of.leaf(j, nr, et0))
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 1n, enr) : {Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Env.n(se2), 1n+Env.n(se1), 1n+(1n+n), env.snoc.n(se1, Nt.Exp.loc{1n+m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(se1), 1n+n, hn1)))
      +sub_ins = Gen.c(Sl.Code.gen(c1, se2, ke, 2n+m))
      +sub = Cd.Ins.code(sub_ins, 2n+m, q)
      %Equal.sym(Nt.Ins, Gen.c(Sl.Arm.gen(Sl.Fields.of(sp), Sl.Tree.leaf{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], sub_ins},
        arm.gen.leaf.c(Sl.Fields.of(sp), nr, j, m, se1, ke, c1)) :
        Le(Nat.add(Out.w(Cd.Ins.code(_, 1n+m, q)), Blocks.w(bs1)), Nat.add(Nat.add(80n, Nat.add(Nat.mul(4n, By.Fields.cost(sp, nr, 1n)), Nat.mul(4n, ch))), Nat.add(Out.w(q), Blocks.w(bs))))
      Li.le([Out.w(Cd.Ins.code(Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], sub_ins}, 1n+m, q)), Out.w(sub), Blocks.w(bs1), By.Fields.cost(sp, nr, 1n), ch, Out.w(q), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{61n}, Li.V{1n}}},
         Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.M{4n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{6n}}}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.P{Li.C{80n}, Li.P{Li.M{4n, Li.V{3n}}, Li.M{4n, Li.V{4n}}}}, Li.P{Li.V{5n}, Li.V{6n}}}, (ins.fix1.w(Nt.Test.ptr{}, Nt.Exp.loc{m}, Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), sub_ins, 1n+m, q, {==}, {==}), (hsub(se2, 2n+m, q, hs2, hn2), {==})))
    case Sl.Tree.none{} Nt.Special.none{} _:
      +es = Sl.Exp.loads(nr, m, 0n)
      +se2 = Sl.Env.with(es, se1)
      +hnr : Le(Nat.add(nr, 0n), 1000n) =
        Li.le([nr], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.C{1000n}, (K.lt.le(nr, 16n, hlt), {==}))
      +hs2 = env.with.simple(es, se1, exp.loads.simple(nr, m, 0n, hnr), hs1)
      +hn2 : {Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Env.n(se2), Nat.add(List.length(&2, Nt.Exp, es), Env.n(se1)), Nat.add(nr, 1n+n),
          env.with.n(es, se1),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, es), Env.n(se1)), Nat.add(nr, Env.n(se1)), Nat.add(nr, 1n+n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Env.n(se1)), List.length(&2, Nt.Exp, es), nr, exp.loads.len(nr, m, 0n)),
            Equal.cong(Nat, Nat, z => Nat.add(nr, z), Env.n(se1), 1n+n, hn1)))
      Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, 1n+m)), 1n+m, q)), Blocks.w(bs1), ch, Out.w(q), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{4n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{80n}, Li.P{Li.C{0n}, Li.M{4n, Li.V{2n}}}}, Li.P{Li.V{3n}, Li.V{4n}}}, (hsub(se2, 1n+m, q, hs2, hn2), {==}))
    case Sl.Tree.none{} Nt.Special.zero{} _:
      both.arm.gen.let(nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.succ{} _:
      both.arm.gen.let(nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.wnil{} _:
      both.arm.gen.let(nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.wcon{} _:
      both.arm.gen.let(nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.u32{} _:
      both.arm.gen.let(nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)

def both.if.seen.w(+o: Nt.Test, +t: Sl.Tree, +l: Nat, +a: Nt.Ins, +b: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat, +wb: Nat,
  ha: @+q: Cd.Out -> Le(Nat.add(Out.w(Cd.Ins.code(a, m, q)), Blocks.w(bs1)), Nat.add(wa, Nat.add(Out.w(q), Blocks.w(bs)))),
  hb: Le(Nat.add(Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs2)), Nat.add(wb, Nat.add(Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{o, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), a, b}, m, r)), Blocks.w(bs2)),
     Nat.add(Nat.add(Nat.add(22n, Tree.w(t)), Nat.add(wa, wb)), Nat.add(Out.w(r), Blocks.w(bs)))):
  +e = Sl.Exp.seen(t, Nt.Exp.loc{l})
  +u = Cd.Exp.next(e, True{}, m)
  +ok = Cd.Exp.ok2(e, True{}, m)
  +m_out = Cd.Ins.code(b, m, r)
  +h_out = Cd.Ins.code(a, m, m_out)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  Li.le([Out.w(Cd.Exp.need(e, True{}, m, qy)), Tree.w(t), Out.w(qy), Out.w(st), Out.w(h_out), Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), wa, wb, Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}},
     Li.F{Li.V{2n}, Li.P{Li.C{6n}, Li.V{3n}}},
     Li.F{Li.V{3n}, Li.P{Li.C{16n}, Li.V{4n}}},
     Li.F{Li.P{Li.V{4n}, Li.V{7n}}, Li.P{Li.V{8n}, Li.P{Li.V{5n}, Li.V{11n}}}},
     Li.F{Li.P{Li.V{5n}, Li.V{6n}}, Li.P{Li.V{9n}, Li.P{Li.V{10n}, Li.V{7n}}}}], Li.P{Li.V{0n}, Li.V{6n}}, Li.P{Li.P{Li.P{Li.C{22n}, Li.V{1n}}, Li.P{Li.V{8n}, Li.V{9n}}}, Li.P{Li.V{10n}, Li.V{11n}}}, (seen.need.w(t, l, m, qy),
     (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
      (test.steps.w.le(o, Cd.Exp.ref(e, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
       (ha(m_out), (hb, {==}))))))

def both.arm.ins.w(only: Bool, +j: List<&2, Word(8n)>, +nr: Nat, +t: Sl.Tree, +l: Nat, +ch: Nt.Ins, +cm: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wh: Nat, +wm: Nat,
  hh: @+q: Cd.Out -> Le(Nat.add(Out.w(Cd.Ins.code(ch, m, q)), Blocks.w(bs1)), Nat.add(wh, Nat.add(Out.w(q), Blocks.w(bs)))),
  hm: Le(Nat.add(Out.w(Cd.Ins.code(cm, m, r)), Blocks.w(bs2)), Nat.add(wm, Nat.add(Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Out.w(Cd.Ins.code(Sl.Arm.ins(only, j, nr, Sl.Exp.seen(t, Nt.Exp.loc{l}), ch, Sl.Ins.stuck(), cm), m, r)), Blocks.w(bs2)),
     Nat.add(Nat.add(Nat.add(50n, Nat.add(Tree.w(t), Tree.w(t))), Nat.add(wh, wm)), Nat.add(Out.w(r), Blocks.w(bs)))):
  match only:
    case True{}:
      Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.exact{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}, m, r)), Blocks.w(bs2), Tree.w(t), wh, wm, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{22n}, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{50n}, Li.P{Li.V{2n}, Li.V{2n}}}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}, (both.if.seen.w(Nt.Test.exact{j, nr}, t, l, ch, cm, m, r, bs, bs1, bs2, wh, wm, hh, hm), {==}))
    case False{}:
      h2 : @+q: Cd.Out -> Le(Nat.add(Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, m, q)), Blocks.w(bs1)),
                             Nat.add(Nat.add(Nat.add(28n, Tree.w(t)), wh), Nat.add(Out.w(q), Blocks.w(bs)))) =
        +q =>
          Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, m, q)), Blocks.w(bs1), Tree.w(t), wh, Out.w(q), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{22n}, Li.V{2n}}, Li.P{Li.V{3n}, Li.C{6n}}}, Li.P{Li.V{4n}, Li.V{5n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{28n}, Li.V{2n}}, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}, (both.if.seen.w(Nt.Test.count{j, nr}, t, l, ch, Sl.Ins.stuck(), m, q, bs, bs1, bs1, wh, 6n, hh,
               Li.le([Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, q)), Blocks.w(bs1), Out.w(q)], [Li.F{Li.V{0n}, Li.P{Li.C{6n}, Li.V{2n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{6n}, Li.P{Li.V{2n}, Li.V{1n}}}, (ins.stuck.w(m, q), {==}))), {==}))
      Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, m, r)), Blocks.w(bs2), Tree.w(t), wh, wm, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{22n}, Li.V{2n}}, Li.P{Li.P{Li.P{Li.C{28n}, Li.V{2n}}, Li.V{3n}}, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.P{Li.C{50n}, Li.P{Li.V{2n}, Li.V{2n}}}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}, (both.if.seen.w(Nt.Test.ctor{j}, t, l, Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, m, r, bs, bs1, bs2, Nat.add(Nat.add(28n, Tree.w(t)), wh), wm, h2, hm), {==}))

def caps.ok.rel(+as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kn: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  h: CapsOk(as, fenv, kn, i, last, klast)) ->
  Rel(By.Caps.know(By.Atoms.know(as, kn), klast), atoms.syms(Caps.env(Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last)))):
  (_, (hrel, _)) = h
  hrel

# Main inductive theorem: code.both (4 * By.Code.cost words + 16 * Blocks.top0)
# -----------------------------------------------------------------------------

def code.both(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hsl: By.Slim(c),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +hke: {Simple(ke) == True{} : Bool},
  +hn: {Env.n(senv) == n : Nat},
  +he: EnvMatch(fenv, kn),
  +hk: Le(2n, k)) ->
  BothBound(Fa.Code.flat(c, o, fenv, n, bs, u), senv, ke, m, r, bs, By.Code.cost(c, 1n, 2n, kn, k, late)):
  match c hsl:
    case Cd0.Code.stuck{} _:
      both.stuck(senv, ke, m, r, bs, u, Nat.add(2n, By.Late(late, 1n, 2n)),
        Li.le([By.Late(late, 1n, 2n)], Nil{}, Li.C{2n}, Li.P{Li.C{2n}, Li.V{0n}}, {==}))
    case Cd0.Code.ret{+a} _:
      +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      both.leaf(Fl.Code.ret{Fa.Atom.flat(fenv, a)}, senv, ke, m, r, bs, u,
        Nat.add(8n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, k), By.Atom.price(a, kn, 1n)))),
        Li.le([Out.w(Cd.Ins.code(Sl.Ins.give(ea, ke), m, r)), By.Late(late, 1n, 2n), k, By.Atom.price(a, kn, 1n), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{36n}, Li.V{4n}}}, Li.W{8n, Li.C{2n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{8n}, Li.P{Li.V{1n}, Li.P{Li.M{2n, Li.V{2n}}, Li.V{3n}}}}}, Li.V{4n}}, (ins.give.w(ea, ke, m, r, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), hke), (hk, {==}))))
    case Cd0.Code.lit{+v} _:
      +hlw = lit.code.w(v, n, senv, ke, m, r, 36n, hs, LitCont.ret{},
               +a => +n2 => +se2 => +m2 => +hs2 => ins.give.w(Sl.Atom.exp(se2, a), ke, m2, r, atom.simple(se2, a, hs2), hke))
      both.leaf(Fa.Lit.code(v, n, a => m0 => Fl.Code.ret{a}), senv, ke, m, r, bs, u,
        Nat.add(24n, Nat.add(Nat.mul(2n, k), By.Lit.cost(v, 1n, 2n))),
        Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a => m0 => Fl.Code.ret{a}), senv, ke, m)), m, r)), By.Lit.cost(v, 1n, 2n), k, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.M{4n, Li.V{1n}}, Li.P{Li.C{36n}, Li.V{3n}}}}, Li.W{8n, Li.C{2n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{24n}, Li.P{Li.M{2n, Li.V{2n}}, Li.V{1n}}}}, Li.V{3n}}, (hlw, (hk, {==}))))
    case Cd0.Code.eval{+a} _:
      +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      both.leaf(Fl.Code.eval{Fa.Atom.flat(fenv, a)}, senv, ke, m, r, bs, u,
        Nat.add(50n, Nat.add(Nat.mul(3n, By.Late(late, 1n, 2n)), Nat.add(Nat.mul(4n, k), Nat.mul(8n, By.Atom.price(a, kn, 1n))))),
        Li.le([Out.w(Cd.Ins.code(Sl.Ins.eval(ea, ke), m, r)), By.Late(late, 1n, 2n), k, By.Atom.price(a, kn, 1n), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{162n}, Li.V{4n}}}, Li.W{16n, Li.C{2n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{50n}, Li.P{Li.M{3n, Li.V{1n}}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{8n, Li.V{3n}}}}}}, Li.V{4n}}, (ins.eval.w(ea, ke, m, r, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), hke), (hk, {==}))))
    case Cd0.Code.app{+q, +ff, +a} _:
      +ef = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      both.leaf(Fl.Code.app{q, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, a)}, senv, ke, m, r, bs, u,
        Nat.add(By.Two(q, 31n, 39n), Nat.add(Nat.mul(2n, By.Late(late, 1n, 2n)), Nat.add(k, Nat.add(Nat.mul(5n, By.Atom.price(ff, kn, 1n)), By.Atom.price(a, kn, 1n))))),
        Li.le([Out.w(Cd.Ins.code(Sl.Ins.app(q, ef, ea, ke), m, r)), By.Two(q, 31n, 39n), By.Late(late, 1n, 2n), k, By.Atom.price(ff, kn, 1n), By.Atom.price(a, kn, 1n), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{106n}, Li.V{6n}}}, Li.W{4n, Li.C{31n}, Li.V{1n}}, Li.W{4n, Li.C{2n}, Li.V{3n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.V{1n}, Li.P{Li.M{2n, Li.V{2n}}, Li.P{Li.V{3n}, Li.P{Li.M{5n, Li.V{4n}}, Li.V{5n}}}}}}, Li.V{6n}}, (ins.app.w(q, ef, ea, ke, m, r, atom.simple(senv, Fa.Atom.flat(fenv, ff), hs), atom.simple(senv, Fa.Atom.flat(fenv, a), hs), hke), (two.ge(q, 31n, 39n, {==}), (hk, {==})))))
    case Cd0.Code.apply{+t, +ff, +p} _:
      +ef = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +ep = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p))
      +es = {[ef, ep, ke] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(ef), Simple(ep) && (Simple(ke) && True{}), atom.simple(senv, Fa.Atom.flat(fenv, ff), hs),
               K.and.i(Simple(ep), Simple(ke) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, p), hs), K.and.i(Simple(ke), True{}, hke, {==})))
      both.leaf(Fl.Code.apply{t, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, p)}, senv, ke, m, r, bs, u,
        Nat.add(2n, Nat.add(By.Late(late, 1n, 2n), Nat.add(k, Nat.add(By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n))))),
        Li.le([Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, m, r)), By.Late(late, 1n, 2n), k, By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{28n}, Li.V{5n}}},
           Li.W{4n, Li.C{2n}, Li.V{2n}}, Li.W{4n, Li.C{2n}, Li.V{3n}}, Li.W{4n, Li.C{2n}, Li.V{4n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}}}}}, Li.V{5n}}, (jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, m, r, hes), (hk, (atom.price.ge2(fenv, kn, ff, 1n, {==}, he), (atom.price.ge2(fenv, kn, p, 1n, {==}, he), {==}))))))
    case Cd0.Code.call{+fn, +as} _:
      +fas = Fa.Atoms.flat(fenv, as)
      +ds = Fa.Place.args(o, fn)
      +cost = Nat.add(13n, Nat.add(By.Late(late, 1n, 2n), Nat.add(k, By.Args.cost(as, kn, 1n))))
      +hc : Le(Nat.add(20n, Nat.mul(31n, List.length(&2, Fl.Atom, fas))), Nat.mul(4n, cost)) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, fas), List.length(&2, Cd0.Atom, as), atoms.flat.len(fenv, as)) :
          Le(Nat.add(20n, Nat.mul(31n, _)), Nat.mul(4n, cost));
         Li.le([List.length(&2, Cd0.Atom, as), By.Args.cost(as, kn, 1n), By.Late(late, 1n, 2n), k], [Li.W{4n, Li.M{12n, Li.V{0n}}, Li.V{1n}}, Li.W{4n, Li.C{2n}, Li.V{3n}}], Li.P{Li.C{20n}, Li.M{31n, Li.V{0n}}}, Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{1n}}}}}, (args.cost.ge(as, fenv, kn, 1n, {==}, he), (hk, {==}))))
      both.call(Fa.Atoms.fit(ds, fas), ds, fn, fas, n, {==}, senv, ke, m, r, bs, u, cost, hs, hke, hc)
    case Cd0.Code.jump{+fn} _:
      both.leaf(Fl.Code.jump{Nt.Fn.call(fn), Nil{}}, senv, ke, m, r, bs, u,
        Nat.add(5n, Nat.add(By.Late(late, 1n, 2n), k)),
        Li.le([Out.w(Cd.Jump.put([ke], Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), By.Late(late, 1n, 2n), k, Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{12n}, Li.V{3n}}}, Li.W{4n, Li.C{2n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{5n}, Li.P{Li.V{1n}, Li.V{2n}}}}, Li.V{3n}}, (jump.put.w([ke], Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, K.and.i(Simple(ke), True{}, hke, {==})), (hk, {==}))))
    case Cd0.Code.min{+a, +b} _:
      +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +eb = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
      +es = {[ea, eb] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
      +if_ins : Nt.Ins = Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke)}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +o_call = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, o_if)
      +hw_if = ins.if.simple.w(Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke), 1n+m, r, 6n, 36n, {==}, {==},
                 +q => ins.stuck.w(1n+m, q), ins.give.w(Nt.Exp.loc{m}, ke, 1n+m, r, {==}, hke))
      both.leaf(Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, ke, m, r, bs, u,
        Nat.add(29n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, k), Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n))))),
        Li.le([Out.w(o_call), Out.w(o_if), By.Late(late, 1n, 2n), k, By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), Out.w(r)], [Li.F{Li.V{0n}, Li.P{Li.C{22n}, Li.V{1n}}},
           Li.F{Li.V{1n}, Li.P{Li.C{64n}, Li.V{6n}}},
           Li.W{8n, Li.C{2n}, Li.V{3n}}], Li.V{0n}, Li.P{Li.M{4n, Li.P{Li.C{29n}, Li.P{Li.V{2n}, Li.P{Li.M{2n, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{5n}}}}}}, Li.V{6n}}, (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, o_if, hes), (hw_if, (hk, {==})))))
    case Cd0.Code.push{+f, +as, +d} Tuple{Tuple{hone, _}, Tuple{+hf_slim, hd_slim}}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +x1 = By.Code.cost(f, 1n, 2n, fe, 6n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 6n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 6n, False{})
      +bf = By.Block.cost(f, fe, 2n, 6n, x1, x2, x3)
      +csub = By.Code.cost(d, 1n, 2n, kn, 2n, True{})
      +cost = By.Code.cost(Cd0.Code.push{f, as, d}, 1n, 2n, kn, k, late)
      +hok = caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{}))
      +ecnt = caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hrel = caps.ok.rel(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), By.Caps.count(xs), ecnt) : Le(_, 1n);
         K.le.trans(By.Caps.count(xs), List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb : Nat = 1n+List.length(&2, Fl.Atom, Caps.as(cp))
      +se_f = Sl.Env.of(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n))
      +ke_f : Nt.Exp = Nt.Exp.load{Nt.Exp.loc{1n}, 1n}
      +hnb_le : Le(Nat.add(nb, 2n), 1000n) =
        Li.le([List.length(&2, Fl.Atom, Caps.as(cp))], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{2n}}, Li.C{1000n}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n), held.env.simple(nb, Nt.Exp.loc{0n}, 1n, 2n, {==}, hnb_le))
      +hn_f : {Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Env.n(se_f), List.length(&2, Nt.Exp, Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n)), nb,
          env.of.n(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n)), held.env.len(nb, Nt.Exp.loc{0n}, 1n, 2n))
      +he_f : EnvMatch(Fa.Env.of(Caps.env(cp)), fe) = env.of.match(Caps.env(cp), fe, hrel)
      +hfb = code.both(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 6n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      +hft = code.self_top(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 6n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      both.push(cp, o,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => Fa.Code.flat(d, o, fenv, n, bs2, u2),
        senv, ke, m, r, bs, bf, csub, cost, hs, hke, hle1,
        +fn => block.both(f, o, fn, Fl.Way.frame{}, nb, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, fe, 6n, x1, x2, x3, {==}, hs_f, {==}, {==}, {==}, hfb, hft),
        +bs2 => +u2 => code.both(d, o, fenv, n, bs2, u2, senv, Nt.Exp.loc{m}, 1n+m, r, kn, 2n, True{}, hd_slim, hs, {==}, hn, he, {==}),
        Li.le([k, By.Caps.cost(xs, 1n, 2n), bf, csub], [Li.W{4n, Li.C{2n}, Li.V{0n}}], Li.P{Li.C{44n}, Li.P{Li.M{4n, Li.V{2n}}, Li.M{4n, Li.V{3n}}}}, Li.M{4n, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}}, (hk, {==})),
        Li.le([k, By.Caps.cost(xs, 1n, 2n), bf, csub], Nil{}, Li.V{2n}, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}),
        Li.le([k, By.Caps.cost(xs, 1n, 2n), bf, csub], Nil{}, Li.V{3n}, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==}))
    case Cd0.Code.clo{+q, +f, +as, +d} +hslim:
      +hp = K.p2.fst(K.P2(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d))), By.Slim(f), hslim)
      +hone = K.p2.fst(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d)), hp)
      +hd_ret = K.p2.snd(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d)), hp)
      +hf_slim = K.p2.snd(K.P2(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d))), By.Slim(f), hslim)
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      +bf = By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3)
      +hok = caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{}))
      +ecnt = caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hrel = caps.ok.rel(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb : Nat = 1n+List.length(&2, Fl.Atom, Caps.as(cp))
      +nw = Sl.Fun.words(q)
      +se_f = Sl.Env.of(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n))
      +ke_f : Nt.Exp = Nt.Exp.loc{2n}
      +hnb_le : Le(Nat.add(nb, 1n), 1000n) =
        Li.le([List.length(&2, Fl.Atom, Caps.as(cp))], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.C{1000n}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(nb, Nt.Exp.loc{1n}, 0n, 1n, {==}, hnb_le))
      +hn_f : {Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Env.n(se_f), List.length(&2, Nt.Exp, Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n)), nb,
          env.of.n(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n)), held.env.len(nb, Nt.Exp.loc{1n}, 0n, 1n))
      +he_f : EnvMatch(Fa.Env.of(Caps.env(cp)), fe) = env.of.match(Caps.env(cp), fe, hrel)
      +hfb = code.both(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, Cd.Out{0, nw, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      +hft = code.self_top(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, Cd.Out{0, nw, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      +c0 = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.loc(1n)]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(28n, By.Caps.cost(xs, 1n, 2n)), Nat.add(bf, c1))
      %hold.cost.eq.r1(cnt, xs, bf, kw => lt => By.Code.cost(d, 1n, 2n, By.Env.with(kn, [kw]), k, lt), late) :
        BothBound(Fa.Code.flat(Cd0.Code.clo{q, f, as, d}, o, fenv, n, bs, u), senv, ke, m, r, bs, _)
      both.clo(cp, o, q, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => (%fun.words.eq(q) : BlockBound(fn, Fl.Way.fun{q}, nb, Fa.Code.flat(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u), bs, By.Block.cost(f, fe, _, 2n, x1, x2, x3));
                block.both(f, o, fn, Fl.Way.fun{q}, nb, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, fe, 2n, x1, x2, x3, {==}, hs_f, {==}, fun.words.le4(q), {==}, hfb, hft)),
        +fn => +bs2 => +u2 => code.both(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          code.is_ret.slim(d, hd_ret), hs, hke, hn, env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.both(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(1n)]), k, True{},
          code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
          Equal.trans(Nat, Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
          env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk),
        Li.le([bf, c0], Nil{}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
        Li.le([bf, c0], Nil{}, Li.V{0n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([bf, c0], Nil{}, Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.P{Li.C{32n}, Li.P{Li.M{4n, Li.V{1n}}, Li.M{4n, Li.V{2n}}}}, Li.M{4n, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.V{1n}, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.V{2n}, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}))
    case Cd0.Code.exp{+f, +as, +d} +hslim:
      +hp = K.p2.fst(K.P2(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d))), By.Slim(f), hslim)
      +hone = K.p2.fst(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d)), hp)
      +hd_ret = K.p2.snd(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d)), hp)
      +hf_slim = K.p2.snd(K.P2(By.Ok(Nat.is_lt(List.length(&2, Cd0.Atom, as), 2n)), By.Ok(By.Code.is_ret(d))), By.Slim(f), hslim)
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 0n, Nil{})
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      +bf = By.Block.cost(f, fe, 2n, 2n, x1, x2, x3)
      +hok = caps.ok(as, fenv, kn, 0n, Nil{}, Nil{}, he, Unit{})
      +ecnt = caps.ok.len(as, fenv, kn, 0n, Nil{}, Nil{}, hok)
      +hrel = caps.ok.rel(as, fenv, kn, 0n, Nil{}, Nil{}, hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb = List.length(&2, Fl.Atom, Caps.as(cp))
      +se_f = Sl.Env.of(Sl.Exp.loads(nb, 0n, 1n))
      +ke_f : Nt.Exp = Nt.Exp.loc{1n}
      +hnb_le : Le(Nat.add(nb, 1n), 1000n) =
        Li.le([nb], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.C{1n}}, Li.C{1000n}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Exp.loads(nb, 0n, 1n), exp.loads.simple(nb, 0n, 1n, hnb_le))
      +hn_f : {Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Env.n(se_f), List.length(&2, Nt.Exp, Sl.Exp.loads(nb, 0n, 1n)), nb,
          env.of.n(Sl.Exp.loads(nb, 0n, 1n)), exp.loads.len(nb, 0n, 1n))
      +he_f : EnvMatch(Fa.Env.of(Caps.env(cp)), fe) = env.of.match(Caps.env(cp), fe, hrel)
      +hfb = code.both(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      +hft = code.self_top(f, o, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})
      +c0 = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.loc(1n)]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(28n, By.Caps.cost(xs, 1n, 2n)), Nat.add(bf, c1))
      %hold.cost.eq.r1(cnt, xs, bf, kw => lt => By.Code.cost(d, 1n, 2n, By.Env.with(kn, [kw]), k, lt), late) :
        BothBound(Fa.Code.flat(Cd0.Code.exp{f, as, d}, o, fenv, n, bs, u), senv, ke, m, r, bs, _)
      both.exp(cp, o, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => block.both(f, o, fn, Fl.Way.exp{}, nb, Fa.Env.of(Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, fe, 2n, x1, x2, x3, {==}, hs_f, {==}, {==}, {==}, hfb, hft),
        +fn => +bs2 => +u2 => code.both(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          code.is_ret.slim(d, hd_ret), hs, hke, hn, env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.both(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(1n)]), k, True{},
          code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
          Equal.trans(Nat, Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
          env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk),
        Li.le([bf, c0], Nil{}, Li.P{Li.M{4n, Li.V{0n}}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.P{Li.V{0n}, Li.V{1n}}}, {==}),
        Li.le([bf, c0], Nil{}, Li.V{0n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([bf, c0], Nil{}, Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.P{Li.C{32n}, Li.P{Li.M{4n, Li.V{1n}}, Li.M{4n, Li.V{2n}}}}, Li.M{4n, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.V{1n}, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}),
        Li.le([By.Caps.cost(xs, 1n, 2n), bf, c1], Nil{}, Li.V{2n}, Li.P{Li.P{Li.C{28n}, Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, {==}))
    case Cd0.Code.pap{+j, +q, +a, +d} hd_ret:
      +csub = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.loc(1n)]), k, True{})
      +cost = By.Code.cost(Cd0.Code.pap{j, q, a, d}, 1n, 2n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.both(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(1n)]), k, True{},
                code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
                env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk)
      +hct : Le(csub, cost) = Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.V{1n}, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.V{1n}}}, {==})
      flat.with.both2(Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 =>
          both.stuck.from(se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +es = {[Nt.Exp.imm{Nt.Wd.hdr{2n, Fa.Fn.pap(j, q)}}, ea] : List<&2, Nt.Exp>}
          +hes = K.and.i(True{}, Simple(ea) && True{}, {==}, K.and.i(Simple(ea), True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hcel : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)), m, r)), Nat.add(32n, Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.fun{}, es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}), c => Sl.Op.ins(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, senv, m, c))) :
              Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(32n, Out.w(sub)));
             cell.put.w(Nt.Cell.fun{}, es, m, sub, hes))
          both.step(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, c0, senv, se2, ke, m, 1n+m, r, bs, bs2, u2, 32n, csub, cost,
            hcel, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub),
            Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.P{Li.C{32n}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.V{1n}}}}, {==}), hct))
    case Cd0.Code.tup{+q, +a, +b, +d} hd_ret:
      +csub = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.loc(1n)]), k, True{})
      +cost = By.Code.cost(Cd0.Code.tup{q, a, b, d}, 1n, 2n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.both(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(1n)]), k, True{},
                code.is_ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
                env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), hk)
      +hct : Le(csub, cost) = Li.le([By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.V{2n}, Li.P{Li.C{51n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      flat.with.both2(Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 =>
          both.stuck.from(se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +eb = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hcel : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)), m, r)), Nat.add(32n, Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)),
               Nt.Ins.cell{Nt.Cell.pair{q}, es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}), c => Sl.Op.ins(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, m, c))) :
              Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(32n, Out.w(sub)));
             cell.put.w(Nt.Cell.pair{q}, es, m, sub, hes))
          both.step(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, c0, senv, se2, ke, m, 1n+m, r, bs, bs2, u2, 32n, csub, cost,
            hcel, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub),
            Li.le([By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.P{Li.C{32n}, Li.M{4n, Li.V{2n}}}, Li.M{4n, Li.P{Li.C{51n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}}, {==}), hct))
    case Cd0.Code.con{+a, +b, +d} hd_slim:
      +sx = Fa.Env.sym(fenv, a)
      +sy = Fa.Env.sym(fenv, b)
      +kn2 = By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}])
      +csub = By.Code.cost(d, 1n, 2n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.con{a, b, d}, 1n, 2n, kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.both(d, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u, se2, ke, 1n+m, r, kn2, k, False{},
                hd_slim, env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Env.n(se2), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn)),
                env.match.push(fenv, kn, By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}, Fa.Sym.list{n, sx, sy}, he, (env.sym.match(fenv, kn, a, he), env.sym.match(fenv, kn, b, he))), hk)
      +hct : Le(csub, cost) = Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.V{3n}, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}, {==})
      flat.with.both2(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 =>
          both.stuck.from(se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Sym.at(sx))
          +eb = Sl.Atom.exp(senv, Fa.Sym.at(sy))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Sym.at(sx), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Sym.at(sy), hs), {==}))
          +sub = Cd.Ins.code(Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +hcall : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)), m, r)), Nat.add(22n, Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)),
               Nt.Ins.call{Sl.Rt.cons(), es, Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))},
               gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}), c => Sl.Op.ins(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, senv, m, c))) :
              Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(22n, Out.w(sub)));
             call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub, hes))
          both.step(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, c0, senv, se2, ke, m, 1n+m, r, bs, bs2, u2, 22n, csub, cost,
            hcall, (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); hsub),
            Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.P{Li.C{22n}, Li.M{4n, Li.V{3n}}}, Li.M{4n, Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}}}, {==}), hct))
    case Cd0.Code.open{+a, +d} hd_slim:
      +csub = By.Code.cost(d, 1n, 2n, By.Env.with(kn, [By.Know.loc(1n), By.Know.loc(1n)]), k, False{})
      +oc = By.Code.cost(Cd0.Code.open{a, d}, 1n, 2n, kn, k, late)
      both.open(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), n, late,
        x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u),
        x => y => l => By.Code.cost(d, 1n, 2n, By.Env.with(kn, [x, y]), k, l),
        csub, oc, {==}, {==}, senv, ke, m, r, bs, hs, env.sym.match(fenv, kn, a, he),
        +k1 => +k2 => +s1 => +s2 => h1 => h2 =>
          +he2 : EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), By.Env.with(kn, [k1, k2])) =
            (%K.app.assoc(By.Know, kn, [k1], [k2]) : EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), _);
             env.match.push(Fa.Env.push(fenv, s1), By.Env.with(kn, [k1]), k2, s2, env.match.push(fenv, kn, k1, s1, he, h1), h2))
          code.both(d, o, Fa.Env.push(Fa.Env.push(fenv, s1), s2), n, bs, u, senv, ke, m, r, By.Env.with(kn, [k1, k2]), k, late, hd_slim, hs, hke, hn, he2, hk),
        (%K.app.assoc(By.Know, kn, [By.Know.loc(1n)], [By.Know.loc(1n)]) :
          BothBound(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, bs, By.Code.cost(d, 1n, 2n, _, k, False{}));
         code.both(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u,
           Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, By.Env.with(By.Env.with(kn, [By.Know.loc(1n)]), [By.Know.loc(1n)]), k, False{},
           hd_slim, env.with.simple(Sl.Exp.locs(2n, m, Nil{}), senv, {==}, hs), hke,
           Equal.trans(Nat, Env.n(Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)), 2n+Env.n(senv), 2n+n, env.with.n(Sl.Exp.locs(2n, m, Nil{}), senv), Equal.cong(Nat, Nat, z => 2n+z, Env.n(senv), n, hn)),
           env.match.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(1n)]), By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{1n+n}},
             env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==}), {==}), hk)))
    case Cd0.Code.split{+q, +a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.load(1n), By.Know.load(1n)])
      +csub = By.Code.cost(d, 1n, 2n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.split{q, a, d}, 1n, 2n, kn, k, late)
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +hs2 = env.with.simple(Sl.Exp.loads(2n, m, 0n), senv, {==}, hs)
      +hn2 : {Env.n(se2) == 2n+n : Nat} =
        Equal.trans(Nat, Env.n(se2), 2n+Env.n(senv), 2n+n, env.with.n(Sl.Exp.loads(2n, m, 0n), senv), Equal.cong(Nat, Nat, z => 2n+z, Env.n(senv), n, hn))
      +he2 : EnvMatch(Fa.Env.levels(2n, n, fenv), kn2) = env.match.loads(2n, n, fenv, kn, 1n, {==}, he)
      +hc2 : Le(2n, cost) = Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.C{2n}, Li.P{Li.C{51n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==})
      +hct : Le(csub, cost) = Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.V{1n}, Li.P{Li.C{51n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==})
      both.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3)), senv, ke, m, r, cost, hc2,
        _ => _ => flat.with.both2(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3), senv, ke, m, r, bs, cost,
          +bs2 => +u2 => ec0 =>
            both.stuck.from(se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost,
              (%ec0 : BothBound(_, se2, ke, 1n+m, r, bs, csub); code.both(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u, se2, ke, 1n+m, r, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)), hct),
          +c0 => +bs2 => +u2 => ec0 =>
            both.split.if(Fa.Code.needs_pair(c0, n, 8n), q, x, c0, bs2, u2, senv, ke, m, r, bs, csub, cost, hs,
              +q0 => (%ec0 : BothBound(_, se2, ke, 1n+m, q0, bs, csub); code.both(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u, se2, ke, 1n+m, q0, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)),
              Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.P{Li.C{89n}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.P{Li.C{51n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}}, {==}), hct)))
    case Cd0.Code.unpair{+a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.loc(1n), By.Know.load(1n), By.Know.load(1n)])
      +csub = By.Code.cost(d, 1n, 2n, kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.unpair{a, d}, 1n, 2n, kn, k, late)
      +se2 = Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv)
      +hs2 = env.with.simple(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv, {==}, hs)
      +hn2 : {Env.n(se2) == 3n+n : Nat} =
        Equal.trans(Nat, Env.n(se2), 3n+Env.n(senv), 3n+n, env.with.n(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv), Equal.cong(Nat, Nat, z => 3n+z, Env.n(senv), n, hn))
      +he1 = env.match.push(fenv, kn, By.Know.loc(1n), Fa.Sym.atom{Fl.Atom.loc{n}}, he, {==})
      +he2 : EnvMatch(Fa.Env.levels(3n, n, fenv), kn2) =
        (%K.app.assoc(By.Know, kn, [By.Know.loc(1n)], [By.Know.load(1n), By.Know.load(1n)]) : EnvMatch(Fa.Env.levels(2n, 1n+n, Fa.Env.level(fenv, n)), _);
         env.match.loads(2n, 1n+n, Fa.Env.level(fenv, n), By.Env.with(kn, [By.Know.loc(1n)]), 1n, {==}, he1))
      +hc2 : Le(2n, cost) = Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.C{2n}, Li.P{Li.C{64n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==})
      +hct : Le(csub, cost) = Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.V{1n}, Li.P{Li.C{64n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}, {==})
      +hsub = code.both(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u, se2, ke, 2n+m, r, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)
      both.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}), senv, ke, m, r, cost, hc2,
        _ => _ => flat.with.both2(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}, senv, ke, m, r, bs, cost,
          +bs2 => +u2 => ec0 =>
            both.stuck.from(se2, ke, 2n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : BothBound(_, se2, ke, 2n+m, r, bs, csub); hsub), hct),
          +c0 => +bs2 => +u2 => ec0 =>
            +ex = Sl.Atom.exp(senv, x)
            +hex = atom.simple(senv, x, hs)
            +sub_ins = Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))
            +sub = Cd.Ins.code(sub_ins, 2n+m, r)
            +d_ins : Nt.Ins = Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), sub_ins}
            +o_let = Cd.Ins.code(d_ins, 1n+m, r)
            +o_all = Cd.Ins.code(Sl.Ins.pair(ex, d_ins), m, r)
            +hstep : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), m, r)), Nat.add(93n, Out.w(sub))) =
              (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), Sl.Ins.pair(ex, d_ins),
                 gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), Fl.Split.room(), c => Sl.Ins.pair(ex, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), c}))) :
                Le(Out.w(Cd.Ins.code(_, m, r)), Nat.add(93n, Out.w(sub)));
               Li.le([Out.w(o_all), Out.w(o_let), Out.w(sub)], [Li.F{Li.V{0n}, Li.P{Li.C{61n}, Li.V{1n}}},
                  Li.F{Li.V{1n}, Li.P{Li.C{32n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{93n}, Li.V{2n}}, (ins.fix1.w(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), d_ins, m, r, hex, hex), (exp.flag.put.w(m, 1n+m, sub), {==}))))
            both.step(Fl.Code.unpair{x, c0}, c0, senv, se2, ke, m, 2n+m, r, bs, bs2, u2, 93n, csub, cost,
              hstep, (%ec0 : BothBound(_, se2, ke, 2n+m, r, bs, csub); hsub),
              Li.le([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.P{Li.C{93n}, Li.M{4n, Li.V{1n}}}, Li.M{4n, Li.P{Li.C{64n}, Li.P{Li.M{3n, Li.V{0n}}, Li.V{1n}}}}, {==}), hct)))
    case Cd0.Code.data{+a, +d} +hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, 1n, 2n, kn, k, late)
      +cost = By.Code.cost(Cd0.Code.data{a, d}, 1n, 2n, kn, k, late)
      +hc2 : Le(2n, cost) = Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub], Nil{}, Li.C{2n}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      +hle : Le(csub, cost) = Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub], Nil{}, Li.V{2n}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      both.test(x, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.data{x, c3}, senv, ke, m, r, csub, cost, hc2, hle,
        code.both(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk),
        +c0 => +bs2 => +u2 => +ec0 =>
          +ex = Sl.Atom.exp(senv, x)
          +hex = atom.simple(senv, x, hs)
          +sub_ins = Gen.c(Sl.Code.gen(c0, senv, ke, m))
          +ht = both.bound.top(Fa.Flat{c0, bs2, u2}, senv, ke, m, r, bs, csub,
                  (%ec0 : BothBound(_, senv, ke, m, r, bs, csub); code.both(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk)))
          +hif = both.if.stuck.w(Nt.Test.data{}, ex, sub_ins, m, r, bs, bs2, Nat.mul(4n, csub), hex,
                   K.p2.fst(Le(Nat.add(Out.w(Cd.Ins.code(sub_ins, m, Cd.Ins.code(Sl.Ins.stuck(), m, r))), Blocks.w(bs2)), Nat.add(Nat.mul(4n, csub), Nat.add(Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs)))),
                            Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
                            (%ec0 : BothBound(_, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs, csub); code.both(d, o, fenv, n, bs, u, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), kn, k, late, hd_slim, hs, hke, hn, he, hk))))
          (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.data{x, c0}, senv, ke, m)), Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()},
             gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), c, Sl.Ins.stuck()})) :
            Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
           Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2), By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{28n}, Li.M{4n, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.P{Li.C{13n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}}}}, Li.P{Li.V{5n}, Li.V{6n}}}, (hif, {==})),
           K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht,
             max.mono(Nat.add(csub, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
               Li.le([csub, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hle, {==})),
               K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))))
    case Cd0.Code.rfl{+a, +d} +hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, 1n, 2n, kn, k, late)
      +cost = By.Code.cost(Cd0.Code.rfl{a, d}, 1n, 2n, kn, k, late)
      +hc2 : Le(2n, cost) = Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub], Nil{}, Li.C{2n}, Li.P{Li.C{14n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      +hle : Le(csub, cost) = Li.le([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub], Nil{}, Li.V{2n}, Li.P{Li.C{14n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}}, {==})
      both.test(x, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.rfl{x, c3}, senv, ke, m, r, csub, cost, hc2, hle,
        code.both(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk),
        +c0 => +bs2 => +u2 => +ec0 =>
          +ex = Sl.Atom.exp(senv, x)
          +hex = atom.simple(senv, x, hs)
          +sub_ins = Gen.c(Sl.Code.gen(c0, senv, ke, m))
          +ht = both.bound.top(Fa.Flat{c0, bs2, u2}, senv, ke, m, r, bs, csub,
                  (%ec0 : BothBound(_, senv, ke, m, r, bs, csub); code.both(d, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hd_slim, hs, hke, hn, he, hk)))
          +hif = both.if.stuck.w(Nt.Test.rfl{}, ex, sub_ins, m, r, bs, bs2, Nat.mul(4n, csub), hex,
                   K.p2.fst(Le(Nat.add(Out.w(Cd.Ins.code(sub_ins, m, Cd.Ins.code(Sl.Ins.stuck(), m, r))), Blocks.w(bs2)), Nat.add(Nat.mul(4n, csub), Nat.add(Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs)))),
                            Le(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
                            (%ec0 : BothBound(_, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs, csub); code.both(d, o, fenv, n, bs, u, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), kn, k, late, hd_slim, hs, hke, hn, he, hk))))
          (%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.rfl{x, c0}, senv, ke, m)), Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()},
             gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), c, Sl.Ins.stuck()})) :
            Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
           Li.le([Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2), By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), csub, Out.w(r), Blocks.w(bs)], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{28n}, Li.M{4n, Li.V{4n}}}, Li.P{Li.V{5n}, Li.V{6n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.P{Li.C{14n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}}}}, Li.P{Li.V{5n}, Li.V{6n}}}, (hif, {==})),
           K.le.trans(Nat.mul(16n, Blocks.top0(bs2)), Nat.max(Nat.add(csub, 5256n), Nat.mul(16n, Blocks.top0(bs))), Nat.max(Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs))), ht,
             max.mono(Nat.add(csub, 5256n), Nat.add(cost, 5256n), Nat.mul(16n, Blocks.top0(bs)), Nat.mul(16n, Blocks.top0(bs)),
               Li.le([csub, cost], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{5256n}}, Li.P{Li.V{1n}, Li.C{5256n}}, (hle, {==})),
               K.le.refl(Nat.mul(16n, Blocks.top0(bs)))))))
    case Cd0.Code.mat{+a, +j, +h, +m0} Tuple{hh_slim, hm_slim}:
      both.mat(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), j, bs, u, late,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, 1n, 2n, kn, k, late), By.Code.cost(m0, 1n, 2n, kn, k, late), hs, env.sym.match(fenv, kn, a, he),
        +q => code.both(h, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.both(m0, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.more{+a, +h, +m0} Tuple{hh_slim, hm_slim}:
      both.more(By.Atom.know(a, kn), Fa.Env.sym(fenv, a), bs, u,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, 1n, 2n, kn, k, late), By.Code.cost(m0, 1n, 2n, kn, k, late), hs, env.sym.match(fenv, kn, a, he),
        +q => code.both(h, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.both(m0, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.case{+a, +j, +nr, +h, +m0} Tuple{hlt, Tuple{hh_slim, hm_slim}}:
      +x = Fa.Atom.flat(fenv, a)
      +knh = By.Env.with(kn, By.Loads.know(nr, 1n))
      +ch_cost = By.Code.cost(h, 1n, 2n, knh, k, False{})
      +cm_cost = By.Code.cost(m0, 1n, 2n, kn, k, False{})
      +cost = By.Code.cost(Cd0.Code.case{a, j, nr, h, m0}, 1n, 2n, kn, k, late)
      +se1 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hs1 = env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==})
      +hn1 : {Env.n(se1) == 1n+n : Nat} = Equal.trans(Nat, Env.n(se1), 1n+Env.n(senv), 1n+n, env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Env.n(senv), n, hn))
      +he_h = env.match.loads(nr, 1n+n, fenv, kn, 1n, {==}, he)
      +hc2 : Le(2n, cost) = Li.le([By.Atom.price(a, kn, 1n), By.Fields.cost(Nt.Special.of(j), nr, 1n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.C{2n}, Li.P{Li.C{106n}, Li.P{Li.M{3n, Li.V{0n}}, Li.P{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{4n}}}}}, {==})
      +hsum : Le(Nat.add(ch_cost, cm_cost), cost) = Li.le([By.Atom.price(a, kn, 1n), By.Fields.cost(Nt.Special.of(j), nr, 1n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.P{Li.V{3n}, Li.V{4n}}, Li.P{Li.C{106n}, Li.P{Li.M{3n, Li.V{0n}}, Li.P{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{4n}}}}}, {==})
      +hch_le : Le(ch_cost, cost) = Li.le([ch_cost, cm_cost, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hsum, {==}))
      +hcm_le : Le(cm_cost, cost) = Li.le([ch_cost, cm_cost, cost], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{1n}, Li.V{2n}, (hsum, {==}))
      +h_se_d = Sl.Env.with(Sl.Exp.loads(nr, m, 0n), se1)
      +hnr_le : Le(Nat.add(nr, 0n), 1000n) =
        Li.le([nr], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.C{1000n}, (K.lt.le(nr, 16n, hlt), {==}))
      +h_hs_d = env.with.simple(Sl.Exp.loads(nr, m, 0n), se1, exp.loads.simple(nr, m, 0n, hnr_le), hs1)
      +h_hn_d : {Env.n(h_se_d) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Env.n(h_se_d), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(nr, m, 0n)), Env.n(se1)), Nat.add(nr, 1n+n),
          env.with.n(Sl.Exp.loads(nr, m, 0n), se1),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(nr, m, 0n)), Env.n(se1)), Nat.add(nr, Env.n(se1)), Nat.add(nr, 1n+n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Env.n(se1)), List.length(&2, Nt.Exp, Sl.Exp.loads(nr, m, 0n)), nr, exp.loads.len(nr, m, 0n)),
            Equal.cong(Nat, Nat, z => Nat.add(nr, z), Env.n(se1), 1n+n, hn1)))
      both.apart(x, bs, u,
        z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
          bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
          ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}}),
        senv, ke, m, r, cost, hc2,
        _ => _ =>
          flat.or.both(Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
            bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
            ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}},
            h_se_d, 1n+m, se1, 1n+m, senv, ke, m, r, bs, ch_cost, cm_cost, cost,
            +q => code.both(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u, h_se_d, ke, 1n+m, q, knh, k, False{}, hh_slim, h_hs_d, hke, h_hn_d, he_h, hk),
            +bs1 => +u1 => +q => code.both(m0, o, fenv, 1n+n, bs1, u1, se1, ke, 1n+m, q, kn, k, False{}, hm_slim, hs1, hke, hn1, he, hk),
            hsum,
            +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => +ec1 => _ => h1f => h2f =>
              +ex = Sl.Atom.exp(senv, x)
              +hex = atom.simple(senv, x, hs)
              +eat : {Sl.Env.at(se1, n) == Nt.Exp.loc{m} : Nt.Exp} = env.snoc.at(senv, Nt.Exp.loc{m}, n, hn)
              +arm_ins = Gen.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m))
              +ch_ins = Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)))
              +cm_ins = Gen.c(Sl.Code.gen(c2, se1, ke, 1n+m))
              +wh = Nat.add(80n, Nat.add(Nat.mul(4n, By.Fields.cost(Nt.Special.of(j), nr, 1n)), Nat.mul(4n, ch_cost)))
              +wm = Nat.mul(4n, cm_cost)
              +ht1 = both.bound.top(Fa.Flat{c1, bs1, u1}, h_se_d, ke, 1n+m, Cd.Out{0, 1n+m, Nil{}}, bs, ch_cost, h1f(Cd.Out{0, 1n+m, Nil{}}))
              +hm0 : BothBound(Fa.Flat{c2, bs2, u2}, se1, ke, 1n+m, r, bs1, cm_cost) = h2f(r)
              +hmw = both.bound.w(Fa.Flat{c2, bs2, u2}, se1, ke, 1n+m, r, bs1, cm_cost, hm0)
              +ht2 = both.bound.top(Fa.Flat{c2, bs2, u2}, se1, ke, 1n+m, r, bs1, cm_cost, hm0)
              +harm : Le(Nat.add(Out.w(Cd.Ins.code(arm_ins, 1n+m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nat.add(50n, Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Out.w(r), Blocks.w(bs)))) =
                (%Equal.sym(Nt.Ins, arm_ins,
                   Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)),
                     Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins),
                   gen.or3.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(c2, se1, ke, 1n+m),
                     x1 => x2 => x3 => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)), x1, x2, x3))) :
                  Le(Nat.add(Out.w(Cd.Ins.code(_, 1n+m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nat.add(50n, Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Out.w(r), Blocks.w(bs))));
                 %Equal.sym(Nt.Exp, Sl.Env.at(se1, n), Nt.Exp.loc{m}, eat) :
                  Le(Nat.add(Out.w(Cd.Ins.code(Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), _), Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, _, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins), 1n+m, r)), Blocks.w(bs2)),
                    Nat.add(Nat.add(Nat.add(50n, Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Out.w(r), Blocks.w(bs))));
                 both.arm.ins.w(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Tree.named(j), m, ch_ins, cm_ins, 1n+m, r, bs, bs1, bs2, wh, wm,
                   +q => both.arm.gen(Sl.Tree.of(j, nr), Nt.Special.of(j), nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch_cost, {==}, {==}, hs1, hn1, hlt,
                     +se2 => +m2 => +q0 => +hs2 => +hn2 =>
                       K.p2.fst(Le(Nat.add(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(c1, se2, ke, m2)), m2, q0)), Blocks.w(bs1)), Nat.add(Nat.mul(4n, ch_cost), Nat.add(Out.w(q0), Blocks.w(bs)))),
                                Le(Nat.mul(16n, Blocks.top0(bs1)), Nat.max(Nat.add(ch_cost, 5256n), Nat.mul(16n, Blocks.top0(bs)))),
                                (%ec1 : BothBound(_, se2, ke, m2, q0, bs, ch_cost); code.both(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u, se2, ke, m2, q0, knh, k, False{}, hh_slim, hs2, hke, hn2, he_h, hk))), q),
                   hmw))
              ((%Equal.sym(Nt.Ins, Gen.c(Sl.Code.gen(Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}}, senv, ke, m)),
                  Sl.Ins.norm(ex, arm_ins),
                  gen.with.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m), Fl.Norm.room(), c => Sl.Ins.norm(ex, c))) :
                 Le(Nat.add(Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Out.w(r), Blocks.w(bs))));
                Li.le([Out.w(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r)), Out.w(Cd.Ins.code(arm_ins, 1n+m, r)), Blocks.w(bs2),
                        Tree.w(Sl.Tree.named(j)), By.Tree.cost(Sl.Tree.named(j)), By.Fields.cost(Nt.Special.of(j), nr, 1n),
                        ch_cost, cm_cost, By.Atom.price(a, kn, 1n), Out.w(r), Blocks.w(bs)], [Li.F{Li.V{0n}, Li.P{Li.C{61n}, Li.V{1n}}},
                   Li.F{Li.P{Li.V{1n}, Li.V{2n}}, Li.P{Li.P{Li.P{Li.C{50n}, Li.P{Li.V{3n}, Li.V{3n}}}, Li.P{Li.P{Li.C{80n}, Li.P{Li.M{4n, Li.V{5n}}, Li.M{4n, Li.V{6n}}}}, Li.M{4n, Li.V{7n}}}}, Li.P{Li.V{9n}, Li.V{10n}}}},
                   Li.F{Li.M{2n, Li.V{3n}}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.M{4n, Li.P{Li.C{106n}, Li.P{Li.M{3n, Li.V{8n}}, Li.P{Li.P{Li.V{5n}, Li.V{4n}}, Li.P{Li.V{6n}, Li.V{7n}}}}}}, Li.P{Li.V{9n}, Li.V{10n}}}, (ins.fix1.w(Nt.Test.is_ctor{}, ex, ex, Sl.Rt.norm(), arm_ins, m, r, hex, hex), (harm, (tree.w.le(Sl.Tree.named(j)), {==}))))),
               both.or.top(bs, bs1, bs2, ch_cost, cm_cost, cost, ht1, ht2, hch_le, hcm_le))))
    case Cd0.Code.cut{+as, +d} hd_slim:
      code.both(d, o, Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), n, bs, u, senv, ke, m, r, By.Atoms.know(as, kn), k, late,
        hd_slim, hs, hke, hn, env.match.cut(as, fenv, kn, he), hk)

# Section 4: Small sides (Fixed.blocks, Def.call, Def.value)
# ----------------------------------------------------------

def body.len.rln(b: Cd.Body) -> {Body.len(b) == Rln.Body.len(b) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def body.len.from_rln(+b: Cd.Body, +n: Nat, h: {Nat.is_le(Rln.Body.len(b), n) == True{} : Bool}) -> Le(Body.len(b), n):
  %Equal.sym(Nat, Body.len(b), Rln.Body.len(b), body.len.rln(b)) : Le(_, n)
  h

def fun.len.by_rln(+f: Nt.Fun, +n: Nat, h: Le(Rln.Fun.w(f), n)) -> Le(Body.len(Cd.Fun.body(f)), n):
  body.len.from_rln(Cd.Fun.body(f), n, K.le.trans(Rln.Body.len(Cd.Fun.body(f)), Rln.Fun.w(f), n, Rln.fun.w.le(f), h))

def body.top.rto(b: Cd.Body) -> {Body.top(b) == Rto.Body.top(b) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def fun.top.by_rto(+f: Nt.Fun, +n: Nat, h: Le(Rto.Fun.top(f), n)) -> Le(Body.top(Cd.Fun.body(f)), n):
  %Equal.sym(Nat, Body.top(Cd.Fun.body(f)), Rto.Body.top(Cd.Fun.body(f)), body.top.rto(Cd.Fun.body(f))) : Le(_, n)
  K.le.trans(Rto.Body.top(Cd.Fun.body(f)), Rto.Fun.top(f), n, Rto.fun.body.top(f), h)

def fixed.w0(+k: List<&2, Word(8n)>) -> Le(Body.len(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, False{})))), 600n):
  fun.len.by_rln(Sl.Block.fun(Fa.Block.pap(k, False{})), 600n, {==})

def fixed.w1(+k: List<&2, Word(8n)>) -> Le(Body.len(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, True{})))), 600n):
  fun.len.by_rln(Sl.Block.fun(Fa.Block.pap(k, True{})), 600n, {==})

def fixed.w2(+k: List<&2, Word(8n)>) -> Le(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}))), 48n):
  fun.len.by_rln(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}), 48n, {==})

def fixed.w.of(+a: Nat, +b: Nat, +c: Nat, ha: Le(a, 600n), hb: Le(b, 600n), hc: Le(c, 48n)) ->
  Le(Nat.add(a, Nat.add(b, Nat.add(c, 0n))), 1248n):
  Li.le([a, b, c], [Li.F{Li.V{0n}, Li.C{600n}}, Li.F{Li.V{1n}, Li.C{600n}}, Li.F{Li.V{2n}, Li.C{48n}}], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{0n}}}}, Li.C{1248n}, (ha, (hb, (hc, {==}))))

def fixed.blocks.eq(+k: List<&2, Word(8n)>) ->
  {Ws.Fixed.blocks(k) == [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}] : List<&2, Fl.Block>}:
  {==}

def blocks.w.three(+b0: Fl.Block, +b1: Fl.Block, +b2: Fl.Block,
  h0: Le(Body.len(Cd.Fun.body(Sl.Block.fun(b0))), 600n),
  h1: Le(Body.len(Cd.Fun.body(Sl.Block.fun(b1))), 600n),
  h2: Le(Body.len(Cd.Fun.body(Sl.Block.fun(b2))), 48n)) ->
  Le(Blocks.w([b0, b1, b2]), 1248n):
  fixed.w.of(Body.len(Cd.Fun.body(Sl.Block.fun(b0))), Body.len(Cd.Fun.body(Sl.Block.fun(b1))), Body.len(Cd.Fun.body(Sl.Block.fun(b2))), h0, h1, h2)

def fixed.w(+k: List<&2, Word(8n)>) -> Le(Blocks.w(Ws.Fixed.blocks(k)), 1248n):
  %Equal.sym(List<&2, Fl.Block>, Ws.Fixed.blocks(k),
    [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
    fixed.blocks.eq(k)) : Le(Blocks.w(_), 1248n)
  blocks.w.three(Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}),
    Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}},
    fixed.w0(k), fixed.w1(k), fixed.w2(k))

def fixed.top0(+k: List<&2, Word(8n)>) -> Le(Body.top(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, False{})))), 16n):
  fun.top.by_rto(Sl.Block.fun(Fa.Block.pap(k, False{})), 16n, {==})

def fixed.top1(+k: List<&2, Word(8n)>) -> Le(Body.top(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, True{})))), 16n):
  fun.top.by_rto(Sl.Block.fun(Fa.Block.pap(k, True{})), 16n, {==})

def fixed.top2(+k: List<&2, Word(8n)>) -> Le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}))), 16n):
  fun.top.by_rto(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}), 16n, {==})

def blocks.top.three(+b0: Fl.Block, +b1: Fl.Block, +b2: Fl.Block,
  h0: Le(Body.top(Cd.Fun.body(Sl.Block.fun(b0))), 16n),
  h1: Le(Body.top(Cd.Fun.body(Sl.Block.fun(b1))), 16n),
  h2: Le(Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 16n)) ->
  Le(Blocks.top0([b0, b1, b2]), 16n):
  As.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(b0))),
    Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(b1))), Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n)), 16n, h0,
    As.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(b1))), Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n), 16n, h1,
      As.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n, 16n, h2, {==})))

def fixed.top(+k: List<&2, Word(8n)>) -> Le(Blocks.top0(Ws.Fixed.blocks(k)), 16n):
  %Equal.sym(List<&2, Fl.Block>, Ws.Fixed.blocks(k),
    [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
    fixed.blocks.eq(k)) : Le(Blocks.top0(_), 16n)
  blocks.top.three(Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}),
    Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}},
    fixed.top0(k), fixed.top1(k), fixed.top2(k))

def args.zip.len(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>) ->
  Le(List.length(&2, Fl.Atom, Fa.Args.zip(ds, xs)), Nat.mul(2n, List.length(&2, Fl.Atom, xs))):
  match ds xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +xs2}:
      K.le.of_zero(Nat.mul(2n, 1n+List.length(&2, Fl.Atom, xs2)))
    case Con{_, _} Nil{}:
      {==}
    case Con{_, +ds2} Con{_, +xs2}:
      Li.le([List.length(&2, Fl.Atom, Fa.Args.zip(ds2, xs2)), List.length(&2, Fl.Atom, xs2)], [Li.F{Li.V{0n}, Li.M{2n, Li.V{1n}}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.M{2n, Li.P{Li.C{1n}, Li.V{1n}}}, (args.zip.len(ds2, xs2), {==}))

def atoms.levels.len(n: Nat, +i: Nat) -> {List.length(&2, Fl.Atom, Fa.Atoms.levels(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+i)), p, atoms.levels.len(p, 1n+i))

def vals.atoms.len(+i: Nat) -> {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+i : Nat}:
  Equal.trans(Nat, List.length(&2, Fl.Atom, Fa.Vals.atoms(i)), Nat.add(List.length(&2, Fl.Atom, Fa.Atoms.levels(i, 1n)), 1n), 1n+i,
    K.len.app(Fl.Atom, Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}]),
    Equal.trans(Nat, Nat.add(List.length(&2, Fl.Atom, Fa.Atoms.levels(i, 1n)), 1n), Nat.add(i, 1n), 1n+i,
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Fl.Atom, Fa.Atoms.levels(i, 1n)), i, atoms.levels.len(i, 1n)),
      K.add.comm(i, 1n)))

def args.code.w(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool}) ->
  Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
     Nat.add(20n, Nat.mul(62n, List.length(&2, Fl.Atom, xs)))):
  +zs = Fa.Args.zip(ds, xs)
  +h1 : Le(Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
           Nat.add(Nat.mul(31n, List.length(&2, Fl.Atom, zs)), Nat.add(20n, 0n))) =
    atoms.list.w(zs, n, senv, ke, m, Cd.Out{0, m, Nil{}}, 20n, hs, ListCont.jump{Nt.Fn.tree(k), Nil{}},
      +p => +n2 => +se2 => +m2 => +hs2 =>
        jump.put.w([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(k)}, 0n, m2, Cd.Out{0, m, Nil{}},
          K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
  Li.le([Out.w(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
          List.length(&2, Fl.Atom, zs), List.length(&2, Fl.Atom, xs)], [Li.F{Li.V{0n}, Li.P{Li.M{31n, Li.V{1n}}, Li.P{Li.C{20n}, Li.C{0n}}}},
     Li.W{31n, Li.V{1n}, Li.M{2n, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{20n}, Li.M{62n, Li.V{2n}}}, (h1, (args.zip.len(ds, xs), {==})))

def args.code.top(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool}) ->
  Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
     Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs))))):
  +zs = Fa.Args.zip(ds, xs)
  +h1 : Le(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
           Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m)) =
    atoms.list.top(zs, n, senv, ke, m, Cd.Out{0, m, Nil{}}, 2n, hs, ListCont.jump{Nt.Fn.tree(k), Nil{}},
      +p => +n2 => +se2 => +m2 => +hs2 =>
        jump.put.top([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(k)}, 0n, m2, Cd.Out{0, m, Nil{}},
          K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
  K.le.trans(Out.top(Cd.Ins.code(Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
    Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m),
    Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs)))), h1,
    As.max.le(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m,
      Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs)))),
      Li.le([m, List.length(&2, Fl.Atom, zs), List.length(&2, Fl.Atom, xs)], [Li.F{Li.V{1n}, Li.M{2n, Li.V{2n}}}], Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.V{0n}}, Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.M{4n, Li.V{2n}}}}, (args.zip.len(ds, xs), {==})),
      Li.le([m, List.length(&2, Fl.Atom, xs)], Nil{}, Li.V{0n}, Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.M{4n, Li.V{1n}}}}, {==})))

def call.fun.both(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), 18n)) ->
  K.P2(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(143n, Nat.mul(70n, List.length(&2, Bool, qs)))),
       Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), 328n)):
  +ds : List<&2, Bool> = Con{dead, qs}
  +j = List.length(&2, Bool, qs)
  +n : Nat = 1n+j
  +nw : Nat = 2n+j
  +xs = Fa.Atoms.levels(n, 0n)
  +senv = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
  +ke : Nt.Exp = Nt.Exp.loc{n}
  +hs = env.of.simple(Sl.Exp.locs(n, 0n, Nil{}), exp.locs.simple(n, 0n, Nil{}, {==}))
  +g = Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, nw)
  +hw0 = gen.fun.w(g, Nt.Fn.call(k), nw)
  +hw1 : Le(Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(20n, Nat.mul(62n, n))) =
    (%atoms.levels.len(n, 0n) : Le(Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(20n, Nat.mul(62n, _)));
     args.code.w(k, ds, xs, n, senv, ke, nw, hs, {==}))
  +ht0 = gen.fun.top(g, Nt.Fn.call(k), nw)
  +ht1 : Le(Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, n)))) =
    (%atoms.levels.len(n, 0n) : Le(Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, _))));
     args.code.top(k, ds, xs, n, senv, ke, nw, hs, {==}))
  +ht_body : Le(Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), 328n) =
    K.le.trans(Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))),
      Nat.max(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), 328n, ht0,
      As.max.le(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), 328n,
        Li.le([j], [Li.F{Li.V{0n}, Li.C{18n}}], Li.P{Li.C{4n}, Li.V{0n}}, Li.C{328n}, (few, {==})),
        Li.le([Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), j], [Li.F{Li.V{0n}, Li.P{Li.C{2n}, Li.P{Li.P{Li.C{2n}, Li.V{1n}}, Li.M{4n, Li.P{Li.C{1n}, Li.V{1n}}}}}},
           Li.W{5n, Li.V{1n}, Li.C{18n}}], Li.V{0n}, Li.C{328n}, (ht1, (few, {==})))))
  (Li.le([Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), j], [Li.F{Li.V{0n}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.P{Li.C{2n}, Li.V{2n}}}, Li.V{1n}}}},
      Li.F{Li.V{1n}, Li.P{Li.C{20n}, Li.M{62n, Li.P{Li.C{1n}, Li.V{2n}}}}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.P{Li.C{143n}, Li.M{70n, Li.V{2n}}}, (hw0, (hw1, {==}))),
   As.max.le(Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), 0n, 328n, ht_body, {==}))

def val.last.both(+d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +hi: Le(i, 18n)) ->
  K.P2(Le(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), Nat.add(97n, Nat.mul(8n, i))),
       Le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 328n)):
  +nw = Sl.Fun.words(d)
  +hnw = fun.words.le4(d)
  +senv = Sl.Env.of(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n))
  +ke : Nt.Exp = Nt.Exp.loc{2n}
  +hi_le : Le(Nat.add(1n+i, 1n), 1000n) =
    Li.le([i], [Li.F{Li.V{0n}, Li.C{18n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.C{1000n}, (hi, {==}))
  +hs = env.of.simple(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(1n+i, Nt.Exp.loc{1n}, 0n, 1n, {==}, hi_le))
  +xs = Fa.Vals.atoms(i)
  +es : List<&2, Nt.Exp> = List.append(&2, Nt.Exp, Sl.Atom.exps(senv, xs), [ke])
  +hes = exps.simple.app(Sl.Atom.exps(senv, xs), [ke], atoms.simple(senv, xs, hs), {==})
  +elen : {List.length(&2, Nt.Exp, es) == 2n+i : Nat} =
    Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n), 2n+i,
      K.len.app(Nt.Exp, Sl.Atom.exps(senv, xs), [ke]),
      Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n), Nat.add(1n+i, 1n), 2n+i,
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n+i,
          Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), List.length(&2, Fl.Atom, xs), 1n+i, atom.exps.len(senv, xs), vals.atoms.len(i))),
        K.add.comm(1n+i, 1n)))
  +g = Sl.Code.gen(Fl.Code.jump{Nt.Fn.call(k), xs}, senv, ke, nw)
  +hw0 = gen.fun.w(g, Nt.Fn.value(k, i), nw)
  +hw1 : Le(Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.add(4n, Nat.add(Nat.mul(8n, 2n+i), 0n))) =
    (%elen : Le(Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.add(4n, Nat.add(Nat.mul(8n, _), 0n)));
     jump.put.w(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes))
  +ht0 = gen.fun.top(g, Nt.Fn.value(k, i), nw)
  +ht1 = jump.put.top(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes)
  (Li.le([Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))), Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), nw, i], [Li.F{Li.V{0n}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.V{2n}}, Li.V{1n}}}},
      Li.W{8n, Li.V{2n}, Li.C{4n}},
      Li.F{Li.V{1n}, Li.P{Li.C{4n}, Li.P{Li.M{8n, Li.P{Li.C{2n}, Li.V{3n}}}, Li.C{0n}}}}], Li.V{0n}, Li.P{Li.C{97n}, Li.M{8n, Li.V{3n}}}, (hw0, (hnw, (hw1, {==})))),
   K.le.trans(Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))),
     Nat.max(2n+nw, Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}))), 328n, ht0,
     As.max.le(2n+nw, Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), 328n,
       Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{328n}, (hnw, {==})),
       K.le.trans(Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), 328n, ht1,
         As.max.le(2n+nw, nw, 328n,
           Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{328n}, (hnw, {==})),
           Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.V{0n}, Li.C{328n}, (hnw, {==})))))))

def val.mid.both(+d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +hi: Le(i, 17n)) ->
  K.P2(Le(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))), 1213n),
       Le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))), 328n)):
  +nw = Sl.Fun.words(d)
  +hnw = fun.words.le4(d)
  +senv = Sl.Env.of(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n))
  +ke : Nt.Exp = Nt.Exp.loc{2n}
  +hi_le : Le(Nat.add(1n+i, 1n), 1000n) =
    Li.le([i], [Li.F{Li.V{0n}, Li.C{17n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.C{1000n}, (hi, {==}))
  +hs = env.of.simple(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(1n+i, Nt.Exp.loc{1n}, 0n, 1n, {==}, hi_le))
  +xs = Fa.Vals.atoms(i)
  +g = Sl.Code.gen(Fa.Args.code(k, all, xs, 1n+i), senv, ke, nw)
  +hw0 = gen.fun.w(g, Nt.Fn.value(k, i), nw)
  +hw1 : Le(Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(20n, Nat.mul(62n, 1n+i))) =
    (%vals.atoms.len(i) : Le(Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(20n, Nat.mul(62n, _)));
     args.code.w(k, all, xs, 1n+i, senv, ke, nw, hs, {==}))
  +ht0 = gen.fun.top(g, Nt.Fn.value(k, i), nw)
  +ht1 : Le(Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, 1n+i)))) =
    (%vals.atoms.len(i) : Le(Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, _))));
     args.code.top(k, all, xs, 1n+i, senv, ke, nw, hs, {==}))
  (Li.le([Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))), Out.w(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), nw, i], [Li.F{Li.V{0n}, Li.P{Li.C{45n}, Li.P{Li.M{8n, Li.V{2n}}, Li.V{1n}}}},
      Li.W{8n, Li.V{2n}, Li.C{4n}},
      Li.F{Li.V{1n}, Li.P{Li.C{20n}, Li.M{62n, Li.P{Li.C{1n}, Li.V{3n}}}}},
      Li.W{62n, Li.V{3n}, Li.C{17n}}], Li.V{0n}, Li.C{1213n}, (hw0, (hnw, (hw1, (hi, {==}))))),
   K.le.trans(Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))),
     Nat.max(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), 328n, ht0,
     As.max.le(2n+nw, Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), 328n,
       Li.le([nw], [Li.F{Li.V{0n}, Li.C{4n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.C{328n}, (hnw, {==})),
       Li.le([Out.top(Cd.Ins.code(Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), nw, i], [Li.F{Li.V{0n}, Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.M{4n, Li.P{Li.C{1n}, Li.V{2n}}}}}},
          Li.F{Li.V{1n}, Li.C{4n}}, Li.W{4n, Li.V{2n}, Li.C{17n}}], Li.V{0n}, Li.C{328n}, (ht1, (hnw, (hi, {==})))))))

def vals.blocks.both(rest: List<&2, Bool>, +d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +j: Nat,
  +eqj: {Nat.add(i, List.length(&2, Bool, rest)) == j : Nat}, +hj: Le(j, 18n)) ->
  K.P2(Le(Blocks.w(Fa.Vals.blocks(Con{d, rest}, k, i, all)), Nat.add(Nat.add(97n, Nat.mul(8n, j)), Nat.mul(1213n, List.length(&2, Bool, rest)))),
       Le(Blocks.top0(Fa.Vals.blocks(Con{d, rest}, k, i, all)), 328n)):
  match rest eqj:
    case Nil{} e0:
      +ei : {i == j : Nat} = Equal.trans(Nat, i, Nat.add(i, 0n), j, Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), e0)
      +hlast = val.last.both(d, k, i, (%Equal.sym(Nat, i, j, ei) : Le(_, 18n); hj))
      +w_last = Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}})))
      +t_last = Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}})))
      +hw = K.p2.fst(Le(w_last, Nat.add(97n, Nat.mul(8n, i))), Le(t_last, 328n), hlast)
      +ht = K.p2.snd(Le(w_last, Nat.add(97n, Nat.mul(8n, i))), Le(t_last, 328n), hlast)
      (%ei :
         K.P2(Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n),
                 Nat.add(Nat.add(97n, Nat.mul(8n, _)), 0n)),
              Le(Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n), 328n));
       (Li.le([Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), i], [Li.F{Li.V{0n}, Li.P{Li.C{97n}, Li.M{8n, Li.V{1n}}}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.P{Li.P{Li.C{97n}, Li.M{8n, Li.V{1n}}}, Li.C{0n}}, (hw, {==})),
        As.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n, 328n, ht, {==})))
    case Con{+d2, +r2} e1:
      +e_next : {Nat.add(1n+i, List.length(&2, Bool, r2)) == j : Nat} =
        Equal.trans(Nat, Nat.add(1n+i, List.length(&2, Bool, r2)), Nat.add(i, 1n+List.length(&2, Bool, r2)), j,
          Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, Bool, r2)), 1n+Nat.add(i, List.length(&2, Bool, r2)), K.add.succ(i, List.length(&2, Bool, r2))), e1)
      +hi17 : Le(i, 17n) =
        Li.le([i, List.length(&2, Bool, r2), j], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}, Li.F{Li.V{2n}, Li.C{18n}}], Li.V{0n}, Li.C{17n}, (le.eq(Nat.add(i, 1n+List.length(&2, Bool, r2)), j, e1), (hj, {==})))
      +b_mid = Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))
      +h1 = val.mid.both(d, k, i, all, hi17)
      +hw1 = K.p2.fst(Le(Body.len(b_mid), 1213n), Le(Body.top(b_mid), 328n), h1)
      +ht1 = K.p2.snd(Le(Body.len(b_mid), 1213n), Le(Body.top(b_mid), 328n), h1)
      +h2 = vals.blocks.both(r2, d2, k, 1n+i, all, j, e_next, hj)
      +hw2 = K.p2.fst(Le(Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nat.add(Nat.add(97n, Nat.mul(8n, j)), Nat.mul(1213n, List.length(&2, Bool, r2)))), Le(Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), 328n), h2)
      +ht2 = K.p2.snd(Le(Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nat.add(Nat.add(97n, Nat.mul(8n, j)), Nat.mul(1213n, List.length(&2, Bool, r2)))), Le(Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), 328n), h2)
      (Li.le([Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))),
               Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), j, List.length(&2, Bool, r2)], [Li.F{Li.V{0n}, Li.C{1213n}},
          Li.F{Li.V{1n}, Li.P{Li.P{Li.C{97n}, Li.M{8n, Li.V{2n}}}, Li.M{1213n, Li.V{3n}}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.C{97n}, Li.M{8n, Li.V{2n}}}, Li.M{1213n, Li.P{Li.C{1n}, Li.V{3n}}}}, (hw1, (hw2, {==}))),
       As.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))),
         Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), 328n, ht1, ht2))

def sides.fun.both(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), 18n)) ->
  K.P2(Le(Nat.add(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Blocks.w(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c}))),
          Nat.mul(4n, Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, qs))))),
       K.P2(Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), 328n),
            Le(Blocks.top0(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c})), 328n))):
  +hc = call.fun.both(ns, k, dead, c, qs, few)
  +hcw = K.p2.fst(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(143n, Nat.mul(70n, List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), 328n), hc)
  +hct = K.p2.snd(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(143n, Nat.mul(70n, List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), 328n), hc)
  +hv = vals.blocks.both(qs, dead, k, 0n, Con{dead, qs}, List.length(&2, Bool, qs), {==}, few)
  +hvw = K.p2.fst(Le(Blocks.w(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nat.add(Nat.add(97n, Nat.mul(8n, List.length(&2, Bool, qs))), Nat.mul(1213n, List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), 328n), hv)
  +hvt = K.p2.snd(Le(Blocks.w(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nat.add(Nat.add(97n, Nat.mul(8n, List.length(&2, Bool, qs))), Nat.mul(1213n, List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), 328n), hv)
  (Li.le([Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Blocks.w(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c})), List.length(&2, Bool, qs)], [Li.F{Li.V{0n}, Li.P{Li.C{143n}, Li.M{70n, Li.V{2n}}}},
      Li.F{Li.V{1n}, Li.P{Li.P{Li.C{97n}, Li.M{8n, Li.V{2n}}}, Li.M{1213n, Li.V{2n}}}},
      Li.W{175n, Li.V{2n}, Li.C{18n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.M{4n, Li.P{Li.C{1060n}, Li.M{279n, Li.V{2n}}}}, (hcw, (hvw, (few, {==})))),
   (hct, hvt))

# Section 5: Per-def and whole-program word-length & top-locals bounds
# --------------------------------------------------------------------

def env.nil(s: List<&2, Bool>, -z: Pc.Size) -> Pc.Is.env(s, By.Know.nil{}, z):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def code.of(o: Nv.Out) -> {Pc.Out.of(False{}, o) == Nv.Out.code(o) : Cd0.Code}:
  match o:
    case Nv.Out{_, _, _, _, _}:
      {==}

def Args() -> List<&2, Nv.Pend>:
  [Nv.Pend.arg{False{}}]

def Main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> Cd0.Code:
  Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))

def Two() -> By.Know:
  By.Know.at{2n}

def path.any(path: Bool, +k: List<&2, Word(8n)>) -> Pc.Ok(Ws.Path.ok(path, Some{k})):
  match path:
    case True{}:
      {==}
    case False{}:
      {==}

def two.list(z: Pc.Size) -> K.P2(Le(By.Price(Two(), Pc.Size.r(z)), 8n), Pc.Is.list(Two(), z)):
  match z:
    case Pc.Size.small{}:
      ({==}, {==})
    case Pc.Size.mid{}:
      ({==}, {==})
    case Pc.Size.large{}:
      ({==}, {==})

def nil.list(z: Pc.Size) -> K.P2(Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n), Pc.Is.list(By.Know.nil{}, z)):
  match z:
    case Pc.Size.small{}:
      ({==}, {==})
    case Pc.Size.mid{}:
      ({==}, {==})
    case Pc.Size.large{}:
      ({==}, {==})

def pot.any(path: Bool, +k: List<&2, Word(8n)>, s: List<&2, Bool>, z: Pc.Size, +x: Nat, +w: Nat,
  h: Le(x, Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z)))) -> Le(x, Nat.add(w, Pc.Pot(Args(), Some{k}, path, Nil{}, z))):
  match path:
    case True{}:
      h
    case False{}:
      h

def two.most(path: Bool, z: Pc.Size) -> Le(By.Price(Two(), Pc.Size.r(z)), Pc.A.most(path)):
  match path z:
    case True{} Pc.Size.small{}:
      {==}
    case True{} Pc.Size.mid{}:
      {==}
    case True{} Pc.Size.large{}:
      {==}
    case False{} Pc.Size.small{}:
      {==}
    case False{} Pc.Size.mid{}:
      {==}
    case False{} Pc.Size.large{}:
      {==}

def fun.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +path: Bool, +z: Pc.Size) ->
  Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, Te.count(v), z), 0n), Pc.Cost(Main(sg, k, v, Args()), z, [By.Know.nil{}, Two(), Two()], 2n, False{}))),
     Nat.add(Pc.Room(v), Pc.Pot(Args(), Some{k}, path, Nil{}, z))):
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Args())
  +s = Pc.Out.needs(o)
  +x = Pc.Path.pay(path, Te.count(v), z)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Pot(Args(), Some{k}, path, Nil{}, z)
  +t = two.list(z)
  +b = K.p2.snd(Le(By.Price(Two(), Pc.Size.r(z)), 8n), Pc.Is.list(Two(), z), t)
  +h : Le(Nat.add(320n, Nat.add(Nat.add(x, 0n), Nat.add(u, c))), Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z))) =
    Te.term(sg, v, Nil{}, Some{k}, None{}, Args(), path, False{}, z, True{})({==}, path.any(path, k), {==})(By.Know.nil{}, Two(), Two(), 2n, False{}, ((env.nil(s, z), b), ((two.most(path, z), {==}), {==})))
  %code.of(o) : Le(Nat.add(320n, Nat.add(Nat.add(x, 0n), Pc.Cost(_, z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(w, r))
  Li.le([x, u, c, w, r], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.V{0n}, Li.C{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}}, Li.P{Li.V{3n}, Li.V{4n}}}], Li.P{Li.C{320n}, Li.P{Li.P{Li.V{0n}, Li.C{0n}}, Li.V{1n}}}, Li.P{Li.V{3n}, Li.V{4n}}, (pot.any(path, k, s, z, Nat.add(320n, Nat.add(Nat.add(x, 0n), Nat.add(u, c))), w, h), {==}))

def run.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  Le(Nat.add(320n, Pc.Cost(Main(sg, k, v, Nil{}), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})),
     Nat.add(Pc.Room(v), Pc.Size.pick(z, 396n, 406n, 534n))):
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
  +s = Pc.Out.needs(o)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Size.pick(z, 396n, 406n, 534n)
  +t = nil.list(z)
  +a = K.p2.fst(Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n), Pc.Is.list(By.Know.nil{}, z), t)
  +b = K.p2.snd(Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n), Pc.Is.list(By.Know.nil{}, z), t)
  %code.of(o) : Le(Nat.add(320n, Pc.Cost(_, z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(w, r))
  Li.le([u, c, w, r], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.C{0n}, Li.C{0n}}, Li.P{Li.V{0n}, Li.V{1n}}}}, Li.P{Li.V{2n}, Li.V{3n}}}], Li.P{Li.C{320n}, Li.V{0n}}, Li.P{Li.V{2n}, Li.V{3n}}, (Te.term(sg, v, Nil{}, Some{k}, None{}, Nil{}, False{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, ((env.nil(s, z), b), ((a, {==}), {==}))), {==}))

def Rest(r: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match r:
    case Some{Con{_, ds}}:
      Fc.Flags.take(18n, ds)
    case _:
      Nil{}

def first(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> {Fc.Flags.first(d, r) == Con{d, Rest(r)} : List<&2, Bool>}:
  match r:
    case Some{Con{_, _}}:
      {==}
    case Some{Nil{}}:
      {==}
    case None{}:
      {==}

def take.few(n: Nat, ds: List<&2, Bool>) -> K.P2(Le(List.length(&2, Bool, Fc.Flags.take(n, ds)), n), Le(List.length(&2, Bool, Fc.Flags.take(n, ds)), List.length(&2, Bool, ds))):
  match n ds:
    case 0n Nil{}:
      ({==}, {==})
    case 0n Con{_, +r}:
      ({==}, {==})
    case 1n+_ Nil{}:
      ({==}, {==})
    case 1n+(+p) Con{_, +r}:
      take.few(p, r)

def some.sum(+b: Nat, +eb: Le(4995n, b), +i: Nat, +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(278n, i), 0n), x1)), Nat.add(Nat.mul(64n, n), 494n)),
  h2: Le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(273n, i), 0n), x2)), Nat.add(Nat.mul(64n, n), 528n)),
  h3: Le(Nat.add(320n, Nat.add(Nat.add(Nat.mul(12n, i), 0n), x3)), Nat.add(Nat.mul(64n, n), 419n)),
  +some: Le(1n+j, i), +few: Le(j, 18n), +ht: Le(3n, t)) ->
  Le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.le([i, x1, n, j, l, t], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.M{278n, Li.V{0n}}, Li.C{0n}}, Li.V{1n}}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{494n}}}, Li.W{278n, Li.P{Li.C{1n}, Li.V{3n}}, Li.V{0n}}, Li.F{Li.V{3n}, Li.C{18n}}, Li.W{64n, Li.C{3n}, Li.V{5n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{3n}}}, Li.P{Li.C{42n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{1n}}}}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{2n}}}, Li.C{3n}}}}, (h1, (some, (few, (ht, {==}))))),
    Li.le([i, x2, n, j, l, t], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.M{273n, Li.V{0n}}, Li.C{0n}}, Li.V{1n}}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{528n}}}, Li.W{273n, Li.P{Li.C{1n}, Li.V{3n}}, Li.V{0n}}, Li.W{6n, Li.V{3n}, Li.C{18n}}, Li.W{64n, Li.C{3n}, Li.V{5n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{3n}}}, Li.P{Li.C{47n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{1n}}}}, Li.P{Li.C{123n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{2n}}}, Li.C{3n}}}}}, (h2, (some, (few, (ht, {==}))))),
    Li.le([i, x3, n, j, l, t, b], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.M{12n, Li.V{0n}}, Li.C{0n}}, Li.V{1n}}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{419n}}}, Li.W{12n, Li.P{Li.C{1n}, Li.V{3n}}, Li.V{0n}}, Li.W{267n, Li.V{3n}, Li.C{18n}}, Li.F{Li.C{4995n}, Li.V{6n}}, Li.W{64n, Li.C{3n}, Li.V{5n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{3n}}}, Li.P{Li.C{61n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{1n}}}}, Li.P{Li.V{6n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{4n}}, Li.P{Li.V{5n}, Li.V{2n}}}, Li.C{3n}}}}}, (h3, (some, (few, (eb, (ht, {==})))))))

def none.sum(+b: Nat, +eb: Le(4995n, b), +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x1)), Nat.add(Nat.mul(64n, n), 246n)),
  h2: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x2)), Nat.add(Nat.mul(64n, n), 261n)),
  h3: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), x3)), Nat.add(Nat.mul(64n, n), 407n)),
  +zero: Le(j, 0n), +ht: Le(3n, t)) ->
  Le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, Nat.add(1372n, Nat.mul(279n, j)), 2n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.le([x1, n, j, l, t], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.C{0n}, Li.C{0n}}, Li.V{0n}}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{246n}}}, Li.W{279n, Li.V{2n}, Li.C{0n}}, Li.W{64n, Li.C{3n}, Li.V{4n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{2n}}}, Li.P{Li.C{42n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{0n}}}}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{1n}}}, Li.C{3n}}}}, (h1, (zero, (ht, {==})))),
    Li.le([x2, n, j, l, t], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.C{0n}, Li.C{0n}}, Li.V{0n}}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{261n}}}, Li.W{279n, Li.V{2n}, Li.C{0n}}, Li.W{64n, Li.C{3n}, Li.V{4n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{2n}}}, Li.P{Li.C{47n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{0n}}}}, Li.P{Li.C{123n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{1n}}}, Li.C{3n}}}}}, (h2, (zero, (ht, {==})))),
    Li.le([x3, n, j, l, t, b], [Li.F{Li.P{Li.C{320n}, Li.P{Li.P{Li.C{0n}, Li.C{0n}}, Li.V{0n}}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{407n}}}, Li.W{279n, Li.V{2n}, Li.C{0n}}, Li.F{Li.C{4995n}, Li.V{5n}}, Li.W{64n, Li.C{3n}, Li.V{4n}}], Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{2n}}}, Li.P{Li.C{61n}, Li.P{Li.M{2n, Li.C{2n}}, Li.V{0n}}}}, Li.P{Li.V{5n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{3n}}, Li.P{Li.V{4n}, Li.V{1n}}}, Li.C{3n}}}}}, (h3, (zero, (eb, (ht, {==}))))))

def run.sum(+b: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(320n, x1), Nat.add(Nat.mul(64n, n), 396n)),
  h2: Le(Nat.add(320n, x2), Nat.add(Nat.mul(64n, n), 406n)),
  h3: Le(Nat.add(320n, x3), Nat.add(Nat.mul(64n, n), 534n))) ->
  Le(Nat.add(0n, Kt.Cost(b, 1n, x1, x2, x3)), Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, 0n, 1n, x1, x2, x3, Nat.mul(64n, Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(t, n)), 3n))),
    Li.le([x1, n, l, t], [Li.F{Li.P{Li.C{320n}, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{396n}}}], Li.P{Li.C{0n}, Li.P{Li.C{42n}, Li.P{Li.M{2n, Li.C{1n}}, Li.V{0n}}}}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{1n}}}, Li.C{3n}}}}, (h1, {==})),
    Li.le([x2, n, l, t], [Li.F{Li.P{Li.C{320n}, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{406n}}}], Li.P{Li.C{0n}, Li.P{Li.C{47n}, Li.P{Li.M{2n, Li.C{1n}}, Li.V{0n}}}}, Li.P{Li.C{123n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{1n}}}, Li.C{3n}}}}}, (h2, {==})),
    Li.le([x3, n, l, t, b], [Li.F{Li.P{Li.C{320n}, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{534n}}}], Li.P{Li.C{0n}, Li.P{Li.C{61n}, Li.P{Li.M{2n, Li.C{1n}}, Li.V{0n}}}}, Li.P{Li.V{4n}, Li.M{64n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.P{Li.V{3n}, Li.V{1n}}}, Li.C{3n}}}}}, (h3, {==})))

def Def.fun(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd0.Code:
  Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Main(sg, k, v, Args())}

def Def.run(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd0.Code:
  Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Main(sg, k, v, Nil{})}

def slim.with(fd: Bool, +c: Cd0.Code, h: By.Slim(c)) -> By.Slim(Who.Code.with(fd, c)):
  match fd:
    case True{}:
      Who.slim.whole(c, h)
    case False{}:
      h

def main.cost.with(fd: Bool, +c: Cd0.Code, +x: By.Know, +nw: Nat) -> {By.Main.cost(Who.Code.with(fd, c), x, nw) == By.Main.cost(c, x, nw) : Nat}:
  match fd:
    case True{}:
      Who.main.cost.whole(c, x, nw)
    case False{}:
      {==}

def max.zero(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.comm(a: Nat, b: Nat) -> {Nat.max(a, b) == Nat.max(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.max(p, q), Nat.max(q, p), max.comm(p, q))

def max.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.max(Nat.max(a, b), c) == Nat.max(a, Nat.max(b, c)) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+p 1n+q 1n+r:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.max(Nat.max(p, q), r), Nat.max(p, Nat.max(q, r)), max.assoc(p, q, r))

def blocks.top0.app.eq(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>) ->
  {Blocks.top0(List.append(&2, Fl.Block, as, bs)) == Nat.max(Blocks.top0(as), Blocks.top0(bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Body.top(Cd.Fun.body(Sl.Block.fun(b)))
      Equal.trans(Nat,
        Nat.max(x, Blocks.top0(List.append(&2, Fl.Block, rest, bs))),
        Nat.max(x, Nat.max(Blocks.top0(rest), Blocks.top0(bs))),
        Nat.max(Nat.max(x, Blocks.top0(rest)), Blocks.top0(bs)),
        Equal.cong(Nat, Nat, z => Nat.max(x, z), Blocks.top0(List.append(&2, Fl.Block, rest, bs)), Nat.max(Blocks.top0(rest), Blocks.top0(bs)), blocks.top0.app.eq(rest, bs)),
        Equal.sym(Nat, Nat.max(Nat.max(x, Blocks.top0(rest)), Blocks.top0(bs)), Nat.max(x, Nat.max(Blocks.top0(rest), Blocks.top0(bs))), max.assoc(x, Blocks.top0(rest), Blocks.top0(bs))))

def blocks.top0.rev.eq(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>) ->
  {Blocks.top0(Fa.Blocks.rev(bs, r)) == Nat.max(Blocks.top0(bs), Blocks.top0(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Body.top(Cd.Fun.body(Sl.Block.fun(b)))
      +y = Blocks.top0(rest)
      +z = Blocks.top0(r)
      Equal.trans(Nat,
        Blocks.top0(Fa.Blocks.rev(rest, Con{b, r})),
        Nat.max(y, Nat.max(x, z)),
        Nat.max(Nat.max(x, y), z),
        blocks.top0.rev.eq(rest, Con{b, r}),
        Equal.trans(Nat, Nat.max(y, Nat.max(x, z)), Nat.max(Nat.max(y, x), z), Nat.max(Nat.max(x, y), z),
          Equal.sym(Nat, Nat.max(Nat.max(y, x), z), Nat.max(y, Nat.max(x, z)), max.assoc(y, x, z)),
          Equal.cong(Nat, Nat, u => Nat.max(u, z), Nat.max(y, x), Nat.max(x, y), max.comm(y, x))))

def flat.blocks.both(r: Fa.Flat, +f: Nt.Fn, +n: Nat, +then: List<&2, Fl.Block>, +fc: Nat, +tw: Nat, +tt: Nat,
  hblk: BlockBound(f, Fl.Way.run{}, n, r, Nil{}, fc),
  htw: Le(Blocks.w(then), tw), htt: Le(Blocks.top0(then), tt)) ->
  K.P2(Le(Blocks.w(Fa.Flat.blocks(r, f, n, then)), Nat.add(Nat.mul(4n, fc), tw)),
       Le(Nat.mul(16n, Blocks.top0(Fa.Flat.blocks(r, f, n, then))), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)))):
  match r hblk:
    case Fa.Flat{+c, +bs, _} hb:
      (hbw, hbt) = hb
      +ebw : {Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))) == Nat.add(Blocks.w(then), Blocks.w(bs)) : Nat} =
        Equal.trans(Nat, Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))),
          Nat.add(Blocks.w(then), Blocks.w(Fa.Blocks.rev(bs, Nil{}))), Nat.add(Blocks.w(then), Blocks.w(bs)),
          blocks.w.app(then, Fa.Blocks.rev(bs, Nil{})),
          Equal.cong(Nat, Nat, z => Nat.add(Blocks.w(then), z), Blocks.w(Fa.Blocks.rev(bs, Nil{})), Blocks.w(bs),
            Equal.trans(Nat, Blocks.w(Fa.Blocks.rev(bs, Nil{})), Nat.add(Blocks.w(bs), 0n), Blocks.w(bs), blocks.w.rev(bs, Nil{}), K.add.zero(Blocks.w(bs)))))
      +ebt : {Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))) == Nat.max(Blocks.top0(then), Blocks.top0(bs)) : Nat} =
        Equal.trans(Nat, Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))),
          Nat.max(Blocks.top0(then), Blocks.top0(Fa.Blocks.rev(bs, Nil{}))), Nat.max(Blocks.top0(then), Blocks.top0(bs)),
          blocks.top0.app.eq(then, Fa.Blocks.rev(bs, Nil{})),
          Equal.cong(Nat, Nat, z => Nat.max(Blocks.top0(then), z), Blocks.top0(Fa.Blocks.rev(bs, Nil{})), Blocks.top0(bs),
            Equal.trans(Nat, Blocks.top0(Fa.Blocks.rev(bs, Nil{})), Nat.max(Blocks.top0(bs), 0n), Blocks.top0(bs), blocks.top0.rev.eq(bs, Nil{}), max.zero(Blocks.top0(bs)))))
      +hw : Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{})))),
               Nat.add(Nat.mul(4n, fc), tw)) =
        (%Equal.sym(Nat, Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.add(Blocks.w(then), Blocks.w(bs)), ebw) :
          Le(Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), _), Nat.add(Nat.mul(4n, fc), tw));
         Li.le([Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.w(bs), Blocks.w(then), fc, tw], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.M{4n, Li.V{3n}}, Li.C{0n}}},
            Li.F{Li.V{2n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.P{Li.V{2n}, Li.V{1n}}}, Li.P{Li.M{4n, Li.V{3n}}, Li.V{4n}}, (hbw, (htw, {==}))))
      +hbt2 : Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, 5256n)) =
        (%max.zero(Nat.add(fc, 5256n)) :
          Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), _); hbt)
      +h1 : Le(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))), Nat.add(fc, 5256n)) =
        K.le.trans(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))),
          Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, 5256n),
          Li.le([Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (As.max.l(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs)), {==})), hbt2)
      +h2 : Le(Nat.mul(16n, Blocks.top0(bs)), Nat.add(fc, 5256n)) =
        K.le.trans(Nat.mul(16n, Blocks.top0(bs)),
          Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, 5256n),
          Li.le([Blocks.top0(bs), Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (As.max.r(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs)), {==})), hbt2)
      +ht : Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))))),
               Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt))) =
        (%Equal.sym(Nat, Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.max(Blocks.top0(then), Blocks.top0(bs)), ebt) :
          Le(Nat.mul(16n, Nat.max(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), _)), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)));
         mul16.max.le(Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Nat.max(Blocks.top0(then), Blocks.top0(bs)), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)),
           K.le.trans(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))), Nat.add(fc, 5256n), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)), h1, As.max.l(Nat.add(fc, 5256n), Nat.mul(16n, tt))),
           mul16.max.le(Blocks.top0(then), Blocks.top0(bs), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)),
             K.le.trans(Nat.mul(16n, Blocks.top0(then)), Nat.mul(16n, tt), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)),
               Li.le([Blocks.top0(then), tt], [Li.W{16n, Li.V{0n}, Li.V{1n}}], Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}, (htt, {==})),
               As.max.r(Nat.add(fc, 5256n), Nat.mul(16n, tt))),
             K.le.trans(Nat.mul(16n, Blocks.top0(bs)), Nat.add(fc, 5256n), Nat.max(Nat.add(fc, 5256n), Nat.mul(16n, tt)), h2, As.max.l(Nat.add(fc, 5256n), Nat.mul(16n, tt))))))
      (hw, ht)

def tree.side.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  K.P2(Le(Blocks.w(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))})),
          Nat.add(Nat.mul(4n, By.Main.cost(Def.fun(sg, k, v), Two(), 2n)), 1248n)),
       Le(Nat.mul(16n, Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}))),
          Nat.add(By.Main.cost(Def.fun(sg, k, v), Two(), 2n), 5256n))):
  +c0 = Def.fun(sg, k, v)
  +cw = Who.Code.with(fd, c0)
  +o : Fa.Place = Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}
  +fenv = Fa.Env.of([Fl.Atom.loc{0n}])
  +senv = Sl.Env.of([Nt.Exp.loc{0n}])
  +ke : Nt.Exp = Nt.Exp.loc{1n}
  +kn : List<&2, By.Know> = [Two()]
  +x1 = By.Code.cost(cw, 1n, 2n, kn, 2n, False{})
  +x2 = By.Code.cost(cw, 2n, 3n, kn, 2n, False{})
  +x3 = By.Code.cost(cw, 5n, 5n, kn, 2n, False{})
  +mc = By.Main.cost(cw, Two(), 2n)
  +hsl = slim.with(fd, c0, Sm.def.of(Nv.Sig.fun{1n}, sg, k, v))
  +he : EnvMatch(fenv, kn) = env.of.match([Fl.Atom.loc{0n}], kn, ({==}, Unit{}))
  +hfb = code.both(cw, o, fenv, 1n, Nil{}, 4n, senv, ke, 2n, Cd.Out{0, 2n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hft = code.self_top(cw, o, fenv, 1n, Nil{}, 4n, senv, ke, 2n, Cd.Out{0, 2n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hblk = block.both(cw, o, Nt.Fn.tree(k), Fl.Way.run{}, 1n, fenv, 1n, Nil{}, 4n, senv, ke, 2n, kn, 2n, x1, x2, x3, {==}, {==}, {==}, {==}, {==}, hfb, hft)
  +hres = flat.blocks.both(Fa.Code.flat(cw, o, fenv, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, Ws.Fixed.blocks(k), mc, 1248n, 16n, hblk, fixed.w(k), fixed.top(k))
  +tbs = Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw})
  +hw = K.p2.fst(Le(Blocks.w(tbs), Nat.add(Nat.mul(4n, mc), 1248n)), Le(Nat.mul(16n, Blocks.top0(tbs)), Nat.max(Nat.add(mc, 5256n), 256n)), hres)
  +ht = K.p2.snd(Le(Blocks.w(tbs), Nat.add(Nat.mul(4n, mc), 1248n)), Le(Nat.mul(16n, Blocks.top0(tbs)), Nat.max(Nat.add(mc, 5256n), 256n)), hres)
  %main.cost.with(fd, c0, Two(), 2n) :
    K.P2(Le(Blocks.w(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw})), Nat.add(Nat.mul(4n, _), 1248n)),
         Le(Nat.mul(16n, Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw}))), Nat.add(_, 5256n)))
  (hw, K.le.trans(Nat.mul(16n, Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw}))), Nat.max(Nat.add(mc, 5256n), 256n), Nat.add(mc, 5256n), ht,
    As.max.le(Nat.add(mc, 5256n), 256n, Nat.add(mc, 5256n), K.le.refl(Nat.add(mc, 5256n)),
      Li.le([mc], Nil{}, Li.C{256n}, Li.P{Li.V{0n}, Li.C{5256n}}, {==}))))

def run.side.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  K.P2(Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, Who.Code.with(fd, Def.run(sg, k, v))})),
          Nat.mul(4n, By.Main.cost(Def.run(sg, k, v), By.Know.nil{}, 1n))),
       Le(Nat.mul(16n, Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, Who.Code.with(fd, Def.run(sg, k, v))}))),
          Nat.add(By.Main.cost(Def.run(sg, k, v), By.Know.nil{}, 1n), 5256n))):
  +c0 = Def.run(sg, k, v)
  +cw = Who.Code.with(fd, c0)
  +o : Fa.Place = Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}
  +fenv = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
  +senv = Sl.Env.of(Nil{})
  +ke : Nt.Exp = Nt.Exp.loc{0n}
  +kn : List<&2, By.Know> = [By.Know.nil{}]
  +x1 = By.Code.cost(cw, 1n, 2n, kn, 2n, False{})
  +x2 = By.Code.cost(cw, 2n, 3n, kn, 2n, False{})
  +x3 = By.Code.cost(cw, 5n, 5n, kn, 2n, False{})
  +mc = By.Main.cost(cw, By.Know.nil{}, 1n)
  +hsl = slim.with(fd, c0, Sm.def.of(Nv.Sig.run{}, sg, k, v))
  +he : EnvMatch(fenv, kn) = env.of.match([Fl.Atom.imm{Fl.Val.nil{}}], kn, (Unit{}, Unit{}))
  +hfb = code.both(cw, o, fenv, 0n, Nil{}, 1n, senv, ke, 1n, Cd.Out{0, 1n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hft = code.self_top(cw, o, fenv, 0n, Nil{}, 1n, senv, ke, 1n, Cd.Out{0, 1n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hblk = block.both(cw, o, Nt.Fn.call(k), Fl.Way.run{}, 0n, fenv, 0n, Nil{}, 1n, senv, ke, 1n, kn, 2n, x1, x2, x3, {==}, {==}, {==}, {==}, {==}, hfb, hft)
  +hres = flat.blocks.both(Fa.Code.flat(cw, o, fenv, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, mc, 0n, 0n, hblk, {==}, {==})
  +rbs = Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})
  +hw = K.p2.fst(Le(Blocks.w(rbs), Nat.add(Nat.mul(4n, mc), 0n)), Le(Nat.mul(16n, Blocks.top0(rbs)), Nat.max(Nat.add(mc, 5256n), 0n)), hres)
  +ht = K.p2.snd(Le(Blocks.w(rbs), Nat.add(Nat.mul(4n, mc), 0n)), Le(Nat.mul(16n, Blocks.top0(rbs)), Nat.max(Nat.add(mc, 5256n), 0n)), hres)
  %main.cost.with(fd, c0, By.Know.nil{}, 1n) :
    K.P2(Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), Nat.mul(4n, _)),
         Le(Nat.mul(16n, Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), Nat.add(_, 5256n)))
  (Li.le([Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), mc], [Li.F{Li.V{0n}, Li.P{Li.M{4n, Li.V{1n}}, Li.C{0n}}}], Li.V{0n}, Li.M{4n, Li.V{1n}}, (hw, {==})),
   (%max.zero(Nat.add(mc, 5256n)) :
     Le(Nat.mul(16n, Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), _); ht))

def Least(+l: Nat, +v: Bk.Term) -> Nat:
  Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(3n, Pg.Form.size.term(v))), 3n))

def DefBoth(+c_bs: List<&2, Fl.Block>, +v_bs: List<&2, Fl.Block>, +t_bs: List<&2, Fl.Block>, +n: Nat) -> Data:
  K.P2(Le(Nat.add(Blocks.w(c_bs), Nat.add(Blocks.w(v_bs), Blocks.w(t_bs))), Nat.mul(256n, n)),
       K.P2(Le(Nat.mul(16n, Blocks.top0(c_bs)), Nat.add(Nat.mul(64n, n), 5256n)),
            K.P2(Le(Nat.mul(16n, Blocks.top0(v_bs)), Nat.add(Nat.mul(64n, n), 5256n)),
                 Le(Nat.mul(16n, Blocks.top0(t_bs)), Nat.add(Nat.mul(64n, n), 5256n)))))

def fun.some.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), 18n), +some: Le(1n+List.length(&2, Bool, qs), Te.count(v))) ->
  DefBoth(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  +l = List.length(&2, Word(8n), k)
  +j = List.length(&2, Bool, qs)
  +i = Te.count(v)
  +n = Least(l, v)
  +cw = Who.Code.with(fd, Def.fun(sg, k, v))
  +d : Cd0.Def = Cd0.Def.fun{k, dead, cw}
  +x1 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf : Le(Nat.add(Nat.add(1372n, Nat.mul(279n, j)), f), Nat.mul(64n, n)) =
    some.sum(5000n, {==}, i, j, l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      fun.main(sg, k, v, True{}, Pc.Size.small{}), fun.main(sg, k, v, True{}, Pc.Size.mid{}), fun.main(sg, k, v, True{}, Pc.Size.large{}),
      some, few, {==})
  +hsides = sides.fun.both(ns, k, dead, cw, qs, few)
  Asw = Le(Nat.add(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, d)), Blocks.w(Fa.Def.value(Con{dead, qs}, d))), Nat.mul(4n, Nat.add(1060n, Nat.mul(279n, j))))
  Act = Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, d)), 328n)
  Avt = Le(Blocks.top0(Fa.Def.value(Con{dead, qs}, d)), 328n)
  +hsvw = K.p2.fst(Asw, K.P2(Act, Avt), hsides)
  +hcvt = K.p2.snd(Asw, K.P2(Act, Avt), hsides)
  +hct = K.p2.fst(Act, Avt, hcvt)
  +hvt = K.p2.snd(Act, Avt, hcvt)
  +htree = tree.side.both(fd, sg, nt, k, v, dead)
  Atw = Le(Blocks.w(Fa.Def.tree(nt, d)), Nat.add(Nat.mul(4n, f), 1248n))
  Att = Le(Nat.mul(16n, Blocks.top0(Fa.Def.tree(nt, d))), Nat.add(f, 5256n))
  +htw = K.p2.fst(Atw, Att, htree)
  +htt = K.p2.snd(Atw, Att, htree)
  (Li.le([Blocks.w(Fa.Def.call(ns, Con{dead, qs}, d)), Blocks.w(Fa.Def.value(Con{dead, qs}, d)), Blocks.w(Fa.Def.tree(nt, d)), j, f, n], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.M{4n, Li.P{Li.C{1060n}, Li.M{279n, Li.V{3n}}}}},
      Li.F{Li.V{2n}, Li.P{Li.M{4n, Li.V{4n}}, Li.C{1248n}}},
      Li.W{4n, Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{3n}}}, Li.V{4n}}, Li.M{64n, Li.V{5n}}}], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.M{256n, Li.V{5n}}, (hsvw, (htw, (hf, {==})))),
   (Li.le([Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, d)), n], [Li.W{16n, Li.V{0n}, Li.C{328n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hct, {==})),
    (Li.le([Blocks.top0(Fa.Def.value(Con{dead, qs}, d)), n], [Li.W{16n, Li.V{0n}, Li.C{328n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hvt, {==})),
     Li.le([Blocks.top0(Fa.Def.tree(nt, d)), f, j, n], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{5256n}}},
        Li.F{Li.P{Li.P{Li.C{1372n}, Li.M{279n, Li.V{2n}}}, Li.V{1n}}, Li.M{64n, Li.V{3n}}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{3n}}, Li.C{5256n}}, (htt, (hf, {==}))))))

def fun.none.both.alg(+cw: Nat, +vw: Nat, +tw: Nat, +ct: Nat, +vt: Nat, +tt: Nat, +f: Nat, +n: Nat,
  hsvw: Le(Nat.add(cw, vw), Nat.mul(4n, Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, Nil{}))))),
  htw: Le(tw, Nat.add(Nat.mul(4n, f), 1248n)),
  +hf: Le(Nat.add(1372n, f), Nat.mul(64n, n)),
  hct: Le(ct, 328n),
  hvt: Le(vt, 328n),
  htt: Le(Nat.mul(16n, tt), Nat.add(f, 5256n))) ->
  K.P2(Le(Nat.add(cw, Nat.add(vw, tw)), Nat.mul(256n, n)),
       K.P2(Le(Nat.mul(16n, ct), Nat.add(Nat.mul(64n, n), 5256n)),
            K.P2(Le(Nat.mul(16n, vt), Nat.add(Nat.mul(64n, n), 5256n)),
                 Le(Nat.mul(16n, tt), Nat.add(Nat.mul(64n, n), 5256n))))):
  (Li.le([cw, vw, tw, f, n], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{4240n}},
      Li.F{Li.V{2n}, Li.P{Li.M{4n, Li.V{3n}}, Li.C{1248n}}},
      Li.W{4n, Li.P{Li.C{1372n}, Li.V{3n}}, Li.M{64n, Li.V{4n}}}], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.M{256n, Li.V{4n}}, (hsvw, (htw, (hf, {==})))),
   (Li.le([ct, n], [Li.W{16n, Li.V{0n}, Li.C{328n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hct, {==})),
    (Li.le([vt, n], [Li.W{16n, Li.V{0n}, Li.C{328n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hvt, {==})),
     Li.le([tt, f, n], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{5256n}}},
        Li.F{Li.P{Li.C{1372n}, Li.V{1n}}, Li.M{64n, Li.V{2n}}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{5256n}}, (htt, (hf, {==}))))))

def fun.none.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  DefBoth(Fa.Def.call(ns, [dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value([dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  +l = List.length(&2, Word(8n), k)
  +n = Least(l, v)
  +cw = Who.Code.with(fd, Def.fun(sg, k, v))
  +d : Cd0.Def = Cd0.Def.fun{k, dead, cw}
  +x1 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf : Le(Nat.add(1372n, f), Nat.mul(64n, n)) =
    none.sum(5000n, {==}, 0n, l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      fun.main(sg, k, v, False{}, Pc.Size.small{}), fun.main(sg, k, v, False{}, Pc.Size.mid{}), fun.main(sg, k, v, False{}, Pc.Size.large{}),
      {==}, {==})
  +hsides = sides.fun.both(ns, k, dead, cw, Nil{}, {==})
  Asw = Le(Nat.add(Blocks.w(Fa.Def.call(ns, [dead], d)), Blocks.w(Fa.Def.value([dead], d))), Nat.mul(4n, Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, Nil{})))))
  Act = Le(Blocks.top0(Fa.Def.call(ns, [dead], d)), 328n)
  Avt = Le(Blocks.top0(Fa.Def.value([dead], d)), 328n)
  +hsvw = K.p2.fst(Asw, K.P2(Act, Avt), hsides)
  +hcvt = K.p2.snd(Asw, K.P2(Act, Avt), hsides)
  +hct = K.p2.fst(Act, Avt, hcvt)
  +hvt = K.p2.snd(Act, Avt, hcvt)
  +htree = tree.side.both(fd, sg, nt, k, v, dead)
  Atw = Le(Blocks.w(Fa.Def.tree(nt, d)), Nat.add(Nat.mul(4n, f), 1248n))
  Att = Le(Nat.mul(16n, Blocks.top0(Fa.Def.tree(nt, d))), Nat.add(f, 5256n))
  +htw = K.p2.fst(Atw, Att, htree)
  +htt = K.p2.snd(Atw, Att, htree)
  fun.none.both.alg(Blocks.w(Fa.Def.call(ns, [dead], d)), Blocks.w(Fa.Def.value([dead], d)), Blocks.w(Fa.Def.tree(nt, d)),
    Blocks.top0(Fa.Def.call(ns, [dead], d)), Blocks.top0(Fa.Def.value([dead], d)), Blocks.top0(Fa.Def.tree(nt, d)), f, n,
    hsvw, htw, hf, hct, hvt, htt)

def fun.of.both(r: Maybe<&2, List<&2, Bool>>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool,
  e: {Fc.Term.flags(v) == r : Maybe<&2, List<&2, Bool>>}) ->
  DefBoth(Fa.Def.call(ns, Con{dead, Rest(r)}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, Rest(r)}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  match r e:
    case Some{Con{+x, +ds}} e0:
      +qs = Fc.Flags.take(18n, ds)
      +h = take.few(18n, ds)
      +h1 = K.p2.fst(Le(List.length(&2, Bool, qs), 18n), Le(List.length(&2, Bool, qs), List.length(&2, Bool, ds)), h)
      +h2 = K.p2.snd(Le(List.length(&2, Bool, qs), 18n), Le(List.length(&2, Bool, qs), List.length(&2, Bool, ds)), h)
      fun.some.both(fd, sg, ns, nt, k, v, dead, qs, h1,
        (%Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e0) : Le(1n+List.length(&2, Bool, qs), Te.Flags.count(_)); h2))
    case Some{Nil{}} _:
      fun.none.both(fd, sg, ns, nt, k, v, dead)
    case None{} _:
      fun.none.both(fd, sg, ns, nt, k, v, dead)

def def.with.fun(fd: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.fun{k, dead, c0}) == Cd0.Def.fun{k, dead, Who.Code.with(fd, c0)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.with.run(fd: Bool, +k: List<&2, Word(8n)>, +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.run{k, c0}) == Cd0.Def.run{k, Who.Code.with(fd, c0)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def fun.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  DefBoth(Fa.Def.call(ns, Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v)), Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Def.fun(sg, k, v)})),
          Fa.Def.value(Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v)), Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Def.fun(sg, k, v)})),
          Fa.Def.tree(nt, Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Def.fun(sg, k, v)})),
          Least(List.length(&2, Word(8n), k), v)):
  +d = Nv.Term.is_dead_fun(v)
  +r = Fc.Term.flags(v)
  %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.fun{k, d, Def.fun(sg, k, v)}), Cd0.Def.fun{k, d, Who.Code.with(fd, Def.fun(sg, k, v))}, def.with.fun(fd, k, d, Def.fun(sg, k, v))) :
    DefBoth(Fa.Def.call(ns, Fc.Flags.first(d, r), _), Fa.Def.value(Fc.Flags.first(d, r), _), Fa.Def.tree(nt, _), Least(List.length(&2, Word(8n), k), v))
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Rest(r)}, first(d, r)) :
    DefBoth(Fa.Def.call(ns, _, Cd0.Def.fun{k, d, Who.Code.with(fd, Def.fun(sg, k, v))}), Fa.Def.value(_, Cd0.Def.fun{k, d, Who.Code.with(fd, Def.fun(sg, k, v))}), Fa.Def.tree(nt, Cd0.Def.fun{k, d, Who.Code.with(fd, Def.fun(sg, k, v))}), Least(List.length(&2, Word(8n), k), v))
  fun.of.both(r, fd, sg, ns, nt, k, v, d, {==})

def run.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  DefBoth(Fa.Def.call(ns, Nil{}, Who.Def.with(fd, Cd0.Def.run{k, Def.run(sg, k, v)})),
          Fa.Def.value(Nil{}, Who.Def.with(fd, Cd0.Def.run{k, Def.run(sg, k, v)})),
          Fa.Def.tree(nt, Who.Def.with(fd, Cd0.Def.run{k, Def.run(sg, k, v)})),
          Least(List.length(&2, Word(8n), k), v)):
  +l = List.length(&2, Word(8n), k)
  +n = Least(l, v)
  +cw = Who.Code.with(fd, Def.run(sg, k, v))
  +x1 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +f = By.Fun.cost(1n, x1, x2, x3)
  +hf : Le(Nat.add(0n, f), Nat.mul(64n, n)) =
    run.sum(5000n, l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      run.main(sg, k, v, Pc.Size.small{}), run.main(sg, k, v, Pc.Size.mid{}), run.main(sg, k, v, Pc.Size.large{}))
  +hrside = run.side.both(fd, sg, ns, k, v)
  Arw = Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), Nat.mul(4n, f))
  Art = Le(Nat.mul(16n, Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), Nat.add(f, 5256n))
  +hcw = K.p2.fst(Arw, Art, hrside)
  +hct = K.p2.snd(Arw, Art, hrside)
  %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, Def.run(sg, k, v)}), Cd0.Def.run{k, cw}, def.with.run(fd, k, Def.run(sg, k, v))) :
    DefBoth(Fa.Def.call(ns, Nil{}, _), Fa.Def.value(Nil{}, _), Fa.Def.tree(nt, _), n)
  (Li.le([Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), f, n], [Li.F{Li.V{0n}, Li.M{4n, Li.V{1n}}}, Li.W{4n, Li.P{Li.C{0n}, Li.V{1n}}, Li.M{64n, Li.V{2n}}}], Li.P{Li.V{0n}, Li.C{0n}}, Li.M{256n, Li.V{2n}}, (hcw, (hf, {==}))),
   (Li.le([Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), f, n], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.V{1n}, Li.C{5256n}}},
       Li.F{Li.P{Li.C{0n}, Li.V{1n}}, Li.M{64n, Li.V{2n}}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{5256n}}, (hct, (hf, {==}))),
    ({==}, {==})))

def total.both(takes: Bool, a: Maybe<&2, Nat>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  DefBoth(Fa.Def.call(ns, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))),
          Fa.Def.value(Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))),
          Fa.Def.tree(nt, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))),
          Least(List.length(&2, Word(8n), k), v)):
  match takes a:
    case True{} Some{1n+_}:
      fun.both(fd, sg, ns, nt, k, v)
    case True{} Some{0n}:
      fun.both(fd, sg, ns, nt, k, v)
    case True{} None{}:
      fun.both(fd, sg, ns, nt, k, v)
    case False{} _:
      run.both(fd, sg, ns, nt, k, v)

# Connecting Blocks.w / Blocks.top0 to Ls.Funs.bodies / St.Bodies.len / Lk.Bodies.top
# -----------------------------------------------------------------------------------

def body.len.con(b: Cd.Body, +rest: List<&2, Cd.Body>) ->
  {St.Bodies.len(Con{b, rest}) == Nat.add(Body.len(b), St.Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def body.top.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +acc: Nat) ->
  {Lk.Bodies.top(Con{b, rest}, acc) == Lk.Bodies.top(rest, Nat.max(Body.top(b), acc)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def blocks.each.len(bs: List<&2, Fl.Block>) ->
  {St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{})) == Blocks.w(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat,
        St.Bodies.len(Con{Cd.Fun.body(Sl.Block.fun(b)), Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})}),
        Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(b))), St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{}))),
        Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(b))), Blocks.w(rest)),
        body.len.con(Cd.Fun.body(Sl.Block.fun(b)), Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})),
        Equal.cong(Nat, Nat, z => Nat.add(Body.len(Cd.Fun.body(Sl.Block.fun(b))), z),
          St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})), Blocks.w(rest), blocks.each.len(rest)))

def blocks.each.top(bs: List<&2, Fl.Block>, +acc: Nat) ->
  {Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), acc) == Nat.max(Blocks.top0(bs), acc) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Body.top(Cd.Fun.body(Sl.Block.fun(b)))
      +y = Blocks.top0(rest)
      Equal.trans(Nat,
        Lk.Bodies.top(Con{Cd.Fun.body(Sl.Block.fun(b)), Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})}, acc),
        Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{}), Nat.max(x, acc)),
        Nat.max(Nat.max(x, y), acc),
        body.top.con(Cd.Fun.body(Sl.Block.fun(b)), Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{}), acc),
        Equal.trans(Nat,
          Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{}), Nat.max(x, acc)),
          Nat.max(y, Nat.max(x, acc)), Nat.max(Nat.max(x, y), acc),
          blocks.each.top(rest, Nat.max(x, acc)),
          Equal.trans(Nat, Nat.max(y, Nat.max(x, acc)), Nat.max(Nat.max(y, x), acc), Nat.max(Nat.max(x, y), acc),
            Equal.sym(Nat, Nat.max(Nat.max(y, x), acc), Nat.max(y, Nat.max(x, acc)), max.assoc(y, x, acc)),
            Equal.cong(Nat, Nat, u => Nat.max(u, acc), Nat.max(y, x), Nat.max(x, y), max.comm(y, x)))))

# Plain-code Tab and Def.blocks equality
# --------------------------------------

def Tab(s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.tree{}:
      Land.Known.infos(None{}, Part.Names.at(k, v), all)
    case _:
      Land.Known.infos(Part.Own.at(all, k, v), Part.Names.at(k, v), all)

def Def.blocks.plain(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> List<&2, Fl.Block>:
  match d:
    case Bk.Def{+k, _, +v, _}:
      Who.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v))

def def.blocks.eq.go(s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  ec: {Cf.code(all, k, v) == Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), Cf.core(k, v))) : Cd0.Def},
  ea: {Dr.Info.ds(Part.Info.at(all, k, v)) == Pl.Def.args(Cf.core(k, v)) : List<&2, Bool>}) ->
  {Bp.Def.blocks(Bd.Known.of(0n, all), s, Cf.core(k, v)) ==
   Who.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v)) : List<&2, Fl.Block>}:
  match s:
    case Nt.Side.call{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(Part.Info.at(all, k, v)), Pl.Def.args(d), ea) :
        {Fa.Def.call(Land.Known.infos(Part.Own.at(all, k, v), Part.Names.at(k, v), all), _, Cf.code(all, k, v)) == Fa.Def.call(Land.Known.infos(Part.Own.at(all, k, v), Part.Names.at(k, v), all), Pl.Def.args(d), cw) : List<&2, Fl.Block>}
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.call(Land.Known.infos(Part.Own.at(all, k, v), Part.Names.at(k, v), all), Pl.Def.args(d), z), Cf.code(all, k, v), cw, ec)
    case Nt.Side.value{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(Part.Info.at(all, k, v)), Pl.Def.args(d), ea) :
        {Fa.Def.value(_, Cf.code(all, k, v)) == Fa.Def.value(Pl.Def.args(d), cw) : List<&2, Fl.Block>}
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.value(Pl.Def.args(d), z), Cf.code(all, k, v), cw, ec)
    case Nt.Side.tree{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.tree(Land.Known.infos(None{}, Part.Names.at(k, v), all), z), Cf.code(all, k, v), cw, ec)

def def.blocks.eq(+s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Part.Body.at(all, k, v)) ->
  {Bp.Def.blocks(Bd.Known.of(0n, all), s, Cf.core(k, v)) == Def.blocks.plain(all, s, Cf.core(k, v)) : List<&2, Fl.Block>}:
  +fd = Bw.Book.found(all)
  +sg = Nv.Sigs.of(all)
  +d = Cf.core(k, v)
  def.blocks.eq.go(s, all, k, v, Part.code.with(fd, sg, d), Part.args.same(all, k, v, g))

# Three-side sum for word length over distinct homes <= 256 * Pg.Form.size.defs(ds)
# ---------------------------------------------------------------------------------

def Side.w(+all: List<&2, Bk.Def>, +s: Nt.Side, +d: Bk.Def) -> Nat:
  Blocks.w(Def.blocks.plain(all, s, d))

def Maybe.w(+all: List<&2, Bk.Def>, +s: Nt.Side, m: Maybe<&2, Bk.Def>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{d}:
      Side.w(all, s, d)

def Home.w(+all: List<&2, Bk.Def>, h: Nt.Home, +t: Nm.Trie<Bk.Def>) -> Nat:
  match h:
    case Nt.Home.rt{}:
      0n
    case Nt.Home.def{s, k}:
      Maybe.w(all, s, Nm.Trie.get(Bk.Def, k, t))

def Homes.w(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>) -> Nat:
  match hs:
    case Nil{}:
      0n
    case Con{h, rest}:
      Nat.add(Home.w(all, h, t), Homes.w(all, rest, t))

def Three.w(+all: List<&2, Bk.Def>, +d: Bk.Def) -> Nat:
  Nat.add(Side.w(all, Nt.Side.call{}, d), Nat.add(Side.w(all, Nt.Side.value{}, d), Side.w(all, Nt.Side.tree{}, d)))

def Defs.w(+all: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(Three.w(all, Bd.Def.core(d)), Defs.w(all, rest))

def size.three.term(t: Bk.Term) -> Le(3n, Pg.Form.size.term(t)):
  match t:
    case Bk.Term.Var{i}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.nat(i)))
    case Bk.Term.Ref{k}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.name(k)))
    case Bk.Term.Ann{x, T}:
      K.le.of_zero(Nat.add(2n, Nat.add(Pg.Form.size.term(x), Pg.Form.size.term(T))))
    case Bk.Term.Let{_, v, f}:
      K.le.of_zero(Nat.add(3n, 3n+Nat.add(Pg.Form.size.term(v), Pg.Form.size.term(f))))
    case Bk.Term.Typ{q}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.term(q)))
    case Bk.Term.Min{a, b}:
      K.le.of_zero(Nat.add(2n, Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b))))
    case Bk.Term.All{_, A, B}:
      K.le.of_zero(Nat.add(3n, 3n+Nat.add(Pg.Form.size.term(A), Pg.Form.size.term(B))))
    case Bk.Term.Lam{_, f}:
      K.le.of_zero(Nat.add(2n, 3n+Pg.Form.size.term(f)))
    case Bk.Term.App{_, f, x}:
      K.le.of_zero(Nat.add(3n, 3n+Nat.add(Pg.Form.size.term(f), Pg.Form.size.term(x))))
    case Bk.Term.Sig{_, A, B}:
      K.le.of_zero(Nat.add(3n, 3n+Nat.add(Pg.Form.size.term(A), Pg.Form.size.term(B))))
    case Bk.Term.Tup{_, a, b}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.term(a), Pg.Form.size.term(b))))
    case Bk.Term.Prj{h}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.term(h)))
    case Bk.Term.Enu{ks}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.names(ks)))
    case Bk.Term.Lab{k}:
      K.le.of_zero(Nat.add(1n, Pg.Form.size.name(k)))
    case Bk.Term.Mat{k, h, m}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(h), Pg.Form.size.term(m)))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.term(a), Nat.add(Pg.Form.size.term(b), Pg.Form.size.term(T)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      K.le.of_zero(Nat.add(3n, Nat.add(Pg.Form.size.term(e), Nat.add(Pg.Form.size.term(P), Pg.Form.size.term(f)))))

def size.name.eq(+k: List<&2, Word(8n)>) -> {Pg.Form.size.name(k) == Nat.add(Nat.mul(72n, List.length(&2, Word(8n), k)), 3n) : Nat}:
  K.add.comm(3n, Nat.mul(72n, List.length(&2, Word(8n), k)))

def defs.w.le(+all: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) ->
  Le(Defs.w(all, ds), Nat.mul(256n, Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T1, +v, +o}, +rest}:
      +d0 = Cf.core(k, v)
      +db = total.both(Nv.Term.is_fun(v), Nv.Term.arity(v), Bw.Book.found(all), Nv.Sigs.of(all), Tab(Nt.Side.call{}, all, k, v), Tab(Nt.Side.tree{}, all, k, v), k, v)
      +n0 = Least(List.length(&2, Word(8n), k), v)
      +hw = K.p2.fst(Le(Three.w(all, d0), Nat.mul(256n, n0)),
        K.P2(Le(Nat.mul(16n, Blocks.top0(Def.blocks.plain(all, Nt.Side.call{}, d0))), Nat.add(Nat.mul(64n, n0), 5256n)),
          K.P2(Le(Nat.mul(16n, Blocks.top0(Def.blocks.plain(all, Nt.Side.value{}, d0))), Nat.add(Nat.mul(64n, n0), 5256n)),
               Le(Nat.mul(16n, Blocks.top0(Def.blocks.plain(all, Nt.Side.tree{}, d0))), Nat.add(Nat.mul(64n, n0), 5256n)))), db)
      +hr = defs.w.le(all, rest)
      +hT = size.three.term(T1)
      +en = size.name.eq(k)
      %Equal.sym(Nat, Pg.Form.size.name(k), Nat.add(Nat.mul(72n, List.length(&2, Word(8n), k)), 3n), en) : Le(Nat.add(Three.w(all, d0), Defs.w(all, rest)), Nat.mul(256n, Nat.add(15n, Nat.add(Nat.add(_, Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v))), Pg.Form.size.defs(rest)))))
      Li.le([Three.w(all, d0), Defs.w(all, rest), List.length(&2, Word(8n), k), Pg.Form.size.term(T1), Pg.Form.size.term(v), Pg.Form.size.defs(rest)], [Li.F{Li.V{0n}, Li.M{256n, Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.P{Li.C{3n}, Li.V{4n}}}, Li.C{3n}}}}},
         Li.F{Li.V{1n}, Li.M{256n, Li.V{5n}}},
         Li.W{256n, Li.C{3n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.M{256n, Li.P{Li.C{15n}, Li.P{Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.C{3n}}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.V{5n}}}}, (hw, (hr, (hT, {==}))))

def AvailW(+all: List<&2, Bk.Def>, bc: Bool, bv: Bool, bt: Bool, +d: Bk.Def) -> Nat:
  Nat.add(Bool.pick(Nat, bc, Side.w(all, Nt.Side.call{}, d), 0n),
    Nat.add(Bool.pick(Nat, bv, Side.w(all, Nt.Side.value{}, d), 0n),
            Bool.pick(Nat, bt, Side.w(all, Nt.Side.tree{}, d), 0n)))

def homes.w.set.side.go(s: Nt.Side, +all: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +d0: Bk.Def, +rest: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>,
  bc: Bool, bv: Bool, bt: Bool,
  hc: Plb.HasOk.one(bc, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.call{}, k0}),
  hv: Plb.HasOk.one(bv, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.value{}, k0}),
  ht: Plb.HasOk.one(bt, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.tree{}, k0}),
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> Plb.HasOk(rest, k0, bc2, bv2, bt2) ->
    Le(Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(AvailW(all, bc2, bv2, bt2, d0), Homes.w(all, Plb.Rem(rest, k0), t)))) ->
  Le(Nat.add(Side.w(all, s, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
     Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))):
  match s bc bv bt hc hv ht:
    case Nt.Side.call{} True{} +bv0 +bt0 _ _ _:
      +h = ih(False{}, bv0, bt0, (hn,
        (Plb.has.ok.tail(bv0, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv),
         Plb.has.ok.tail(bt0, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      Li.le([Side.w(all, Nt.Side.call{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bv0, Side.w(all, Nt.Side.value{}, d0), 0n), Bool.pick(Nat, bt0, Side.w(all, Nt.Side.tree{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)], [Li.F{Li.V{1n}, Li.P{Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.V{0n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.V{4n}}, (h, {==}))
    case Nt.Side.call{} False{} _ _ hcf _ _:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.call{}, k0}), hcf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.call{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, False{}, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.call{}, k0})), hself))
    case Nt.Side.value{} +bc0 True{} +bt0 _ _ _:
      +h = ih(bc0, False{}, bt0,
        (Plb.has.ok.tail(bc0, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
         (hn,
          Plb.has.ok.tail(bt0, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      Li.le([Side.w(all, Nt.Side.value{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bc0, Side.w(all, Nt.Side.call{}, d0), 0n), Bool.pick(Nat, bt0, Side.w(all, Nt.Side.tree{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)], [Li.F{Li.V{1n}, Li.P{Li.P{Li.V{2n}, Li.P{Li.C{0n}, Li.V{3n}}}, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.V{2n}, Li.P{Li.V{0n}, Li.V{3n}}}, Li.V{4n}}, (h, {==}))
    case Nt.Side.value{} _ False{} _ _ hvf _:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.value{}, k0}), hvf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.value{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, bc, False{}, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.value{}, k0})), hself))
    case Nt.Side.tree{} +bc0 +bv0 True{} _ _ _:
      +h = ih(bc0, bv0, False{},
        (Plb.has.ok.tail(bc0, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
         (Plb.has.ok.tail(bv0, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv),
          hn)))
      Li.le([Side.w(all, Nt.Side.tree{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bc0, Side.w(all, Nt.Side.call{}, d0), 0n), Bool.pick(Nat, bv0, Side.w(all, Nt.Side.value{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)], [Li.F{Li.V{1n}, Li.P{Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}, Li.V{4n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{0n}}}, Li.V{4n}}, (h, {==}))
    case Nt.Side.tree{} _ _ False{} _ _ htf:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.tree{}, k0}), htf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.tree{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, bc, bv, False{}, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.tree{}, k0})), hself))

def homes.w.set.side(+s: Nt.Side, +all: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +d0: Bk.Def, +rest: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  +hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ho: Plb.HasOk(Con{Nt.Home.def{s, k0}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> Plb.HasOk(rest, k0, bc2, bv2, bt2) ->
    Le(Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(AvailW(all, bc2, bv2, bt2, d0), Homes.w(all, Plb.Rem(rest, k0), t)))) ->
  Le(Nat.add(Side.w(all, s, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
     Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))):
  (hc, (hv, ht)) = ho
  homes.w.set.side.go(s, all, k0, d0, rest, t, bc, bv, bt, hc, hv, ht, hn, ih)

def homes.w.set.if(eq: Bool, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +k0: List<&2, Word(8n)>, +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  +heq: {Sd.Name.is_eq(k, k0) == eq : Bool},
  +hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  ho: Plb.HasOk(Con{Nt.Home.def{s, k}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> Plb.HasOk(rest, k0, bc2, bv2, bt2) ->
    Le(Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(AvailW(all, bc2, bv2, bt2, d0), Homes.w(all, Plb.Rem(rest, k0), t)))) ->
  Le(Nat.add(Maybe.w(all, s, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
     Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Bool.pick(List<&2, Nt.Home>, eq, Plb.Rem(rest, k0), Con{Nt.Home.def{s, k}, Plb.Rem(rest, k0)}), t))):
  match eq heq:
    case True{} e1:
      +ek = Np.name.eq(k, k0, e1)
      %Equal.sym(List<&2, Word(8n)>, k, k0, ek) :
        Le(Nat.add(Maybe.w(all, s, Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
           Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t)))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k0, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Some{d0}, Np.get.same(Bk.Def, k0, Some{d0}, t)) :
        Le(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
           Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t)))
      homes.w.set.side(s, all, k0, d0, rest, t, bc, bv, bt,
        (%ek : {Bp.Homes.has(rest, Nt.Home.def{s, _}) == False{} : Bool}; hn),
        (%ek : Plb.HasOk(Con{Nt.Home.def{s, _}, rest}, k0, bc, bv, bt); ho), ih)
    case False{} e0:
      +eg = Np.get.other(Bk.Def, k, k0, Some{d0}, t, e0)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nm.Trie.get(Bk.Def, k, t), eg) :
        Le(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
           Nat.add(AvailW(all, bc, bv, bt, d0), Nat.add(Maybe.w(all, s, Nm.Trie.get(Bk.Def, k, t)), Homes.w(all, Plb.Rem(rest, k0), t))))
      +h = ih(bc, bv, bt, Plb.has.ok.drop(Nt.Home.def{s, k}, rest, k0, bc, bv, bt, ho))
      Li.le([Maybe.w(all, s, Nm.Trie.get(Bk.Def, k, t)), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t)], [Li.F{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{2n}, Li.P{Li.V{0n}, Li.V{3n}}}, (h, {==}))

def homes.w.set(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +k0: List<&2, Word(8n)>, +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  once: {Bp.Homes.are_once(hs) == True{} : Bool},
  ho: Plb.HasOk(hs, k0, bc, bv, bt)) ->
  Le(Homes.w(all, hs, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(hs, k0), t))):
  match hs once:
    case Nil{} _:
      K.le.of_zero(Nat.add(AvailW(all, bc, bv, bt, d0), 0n))
    case Con{Nt.Home.rt{}, +rest} h0:
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      homes.w.set(all, rest, k0, d0, t, bc, bv, bt, hr, Plb.has.ok.drop(Nt.Home.rt{}, rest, k0, bc, bv, bt, ho))
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = We.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      homes.w.set.if(Sd.Name.is_eq(k, k0), all, s, k, rest, k0, d0, t, bc, bv, bt, {==}, hn, ho,
        +bc2 => +bv2 => +bt2 => ho2 => homes.w.set(all, rest, k0, d0, t, bc2, bv2, bt2, hr, ho2))

def homes.w.empty(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> {Homes.w(all, hs, Nm.Trie.empty{}) == 0n : Nat}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      homes.w.empty(all, rest)
    case Con{Nt.Home.def{_, _}, +rest}:
      homes.w.empty(all, rest)

def homes.w.le(+all: List<&2, Bk.Def>, ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  Le(Homes.w(all, hs, Bd.Defs.of(ds)), Defs.w(all, ds)):
  match ds:
    case Nil{}:
      %Equal.sym(Nat, Homes.w(all, hs, Nm.Trie.empty{}), 0n, homes.w.empty(all, hs)) : Le(_, 0n)
      {==}
    case Con{+d0, +rest}:
      +k0 = Bd.Def.name(d0)
      +c0 = Bd.Def.core(d0)
      +h1 = homes.w.set(all, hs, k0, c0, Bd.Defs.of(rest), True{}, True{}, True{}, once, (Unit{}, (Unit{}, Unit{})))
      +h2 = homes.w.le(all, rest, Plb.Rem(hs, k0), Plb.rem.once(hs, k0, once))
      Li.le([Homes.w(all, hs, Nm.Trie.set(Bk.Def, k0, Some{c0}, Bd.Defs.of(rest))), Three.w(all, c0), Homes.w(all, Plb.Rem(hs, k0), Bd.Defs.of(rest)), Defs.w(all, rest)], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.V{0n}, Li.P{Li.V{1n}, Li.V{3n}}, (h1, (h2, {==})))

# Connect Parts.bodies len and top to Homes.w and Pg.Form.size.defs
# -----------------------------------------------------------------

def funs.bodies.len(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {St.Bodies.len(Ls.Funs.bodies(fs, r)) == Nat.add(St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), St.Bodies.len(r)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +b = Cd.Fun.body(f)
      Equal.trans(Nat,
        St.Bodies.len(Con{b, Ls.Funs.bodies(rest, r)}),
        Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
        Nat.add(St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), St.Bodies.len(r)),
        body.len.con(b, Ls.Funs.bodies(rest, r)),
        Equal.trans(Nat,
          Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
          Nat.add(Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)),
          Nat.add(St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), St.Bodies.len(r)),
          Equal.trans(Nat,
            Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
            Nat.add(Body.len(b), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r))),
            Nat.add(Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)),
            Equal.cong(Nat, Nat, z => Nat.add(Body.len(b), z), St.Bodies.len(Ls.Funs.bodies(rest, r)), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r)), funs.bodies.len(rest, r)),
            Equal.sym(Nat, Nat.add(Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)), Nat.add(Body.len(b), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r))),
              K.add.assoc(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r)))),
          Equal.cong(Nat, Nat, z => Nat.add(z, St.Bodies.len(r)),
            Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}),
            Equal.sym(Nat, St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), Nat.add(Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), body.len.con(b, Ls.Funs.bodies(rest, Nil{}))))))

def funs.bodies.top.step(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +acc: Nat) ->
  {Lk.Bodies.top(Ls.Funs.bodies(fs, r), acc) == Lk.Bodies.top(r, Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), acc)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +b = Cd.Fun.body(f)
      Equal.trans(Nat,
        Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, r)}, acc),
        Lk.Bodies.top(Ls.Funs.bodies(rest, r), Nat.max(Body.top(b), acc)),
        Lk.Bodies.top(r, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc)),
        body.top.con(b, Ls.Funs.bodies(rest, r), acc),
        Equal.trans(Nat,
          Lk.Bodies.top(Ls.Funs.bodies(rest, r), Nat.max(Body.top(b), acc)),
          Lk.Bodies.top(r, Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Body.top(b), acc))),
          Lk.Bodies.top(r, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc)),
          funs.bodies.top.step(rest, r, Nat.max(Body.top(b), acc)),
          Equal.cong(Nat, Nat, z => Lk.Bodies.top(r, z),
            Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Body.top(b), acc)),
            Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc),
            Equal.sym(Nat, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc), Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Body.top(b), acc)), body.top.con(b, Ls.Funs.bodies(rest, Nil{}), acc)))))

def Maybe1.is(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Maybe1.or_else(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def maybe1.none.some(-G: Type, -x: Bk.Term, h: {None{} == Some{x} : Maybe<Bk.Term>}) -> G:
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => Maybe1.is(m), None{}, Some{x}, h))

def maybe1.some.inj(+x: Bk.Term, -y: Bk.Term, h: {Some{x} == Some{y} : Maybe<Bk.Term>}) -> {x == y : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, m => Maybe1.or_else(m, x), Some{x}, Some{y}, h)

def book.get.size.if(eq: Bool, +n: List<&2, Word(8n)>, +T1: Bk.Term, +v0: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  heq: {Sd.Name.is_eq(n, k) == eq : Bool},
  e: {Gh.bod(El.Book.get.if(eq, Bk.Def{n, T1, v0, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>},
  ih: {Gh.bod(El.Book.get(rest, k)) == Some{v} : Maybe<Bk.Term>} -> Le(Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(rest))) ->
  Le(Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(Con{Bk.Def{n, T1, v0, o}, rest})):
  match eq heq e:
    case True{} e1 e2:
      +ek = Np.name.eq(n, k, e1)
      +ev : {v0 == v : Bk.Term} = maybe1.some.inj(v0, v, e2)
      +en = size.name.eq(n)
      +hT = size.three.term(T1)
      %ek : Le(Least(List.length(&2, Word(8n), _), v), Pg.Form.size.defs(Con{Bk.Def{n, T1, v0, o}, rest}))
      %ev : Le(Least(List.length(&2, Word(8n), n), _), Pg.Form.size.defs(Con{Bk.Def{n, T1, v0, o}, rest}))
      %Equal.sym(Nat, Pg.Form.size.name(n), Nat.add(Nat.mul(72n, List.length(&2, Word(8n), n)), 3n), en) : Le(Least(List.length(&2, Word(8n), n), v0), Nat.add(15n, Nat.add(Nat.add(_, Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v0))), Pg.Form.size.defs(rest))))
      Li.le([List.length(&2, Word(8n), n), Pg.Form.size.term(T1), Pg.Form.size.term(v0), Pg.Form.size.defs(rest)], [Li.F{Li.C{3n}, Li.V{1n}}], Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{0n}}, Li.P{Li.C{3n}, Li.V{2n}}}, Li.C{3n}}}, Li.P{Li.C{15n}, Li.P{Li.P{Li.P{Li.M{72n, Li.V{0n}}, Li.C{3n}}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.V{3n}}}, (hT, {==}))
    case False{} _ e2:
      +hr = ih(e2)
      Li.le([Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(rest), Pg.Form.size.name(n), Pg.Form.size.term(T1), Pg.Form.size.term(v0)], [Li.F{Li.V{0n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.C{15n}, Li.P{Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.V{1n}}}, (hr, {==}))

def book.get.size(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) ->
  Le(Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(ds)):
  match ds h:
    case Nil{} e:
      maybe1.none.some(Le(Least(List.length(&2, Word(8n), k), v), 3n), v, e)
    case Con{Bk.Def{+n, +T1, +v0, +o}, +rest} e:
      book.get.size.if(Sd.Name.is_eq(n, k), n, T1, v0, o, rest, k, v, {==}, e, e2 => book.get.size(rest, k, v, e2))

def def.side.top.le.go(s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  db: DefBoth(Def.blocks.plain(all, Nt.Side.call{}, Cf.core(k, v)),
              Def.blocks.plain(all, Nt.Side.value{}, Cf.core(k, v)),
              Def.blocks.plain(all, Nt.Side.tree{}, Cf.core(k, v)),
              Least(List.length(&2, Word(8n), k), v))) ->
  Le(Nat.mul(16n, Blocks.top0(Def.blocks.plain(all, s, Cf.core(k, v)))), Nat.add(Nat.mul(64n, Least(List.length(&2, Word(8n), k), v)), 5256n)):
  match s db:
    case Nt.Side.call{} Tuple{_, Tuple{hc, _}}:
      hc
    case Nt.Side.value{} Tuple{_, Tuple{_, Tuple{hv, _}}}:
      hv
    case Nt.Side.tree{} Tuple{_, Tuple{_, Tuple{_, ht}}}:
      ht

def def.side.top.le(+s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(Nat.mul(16n, Blocks.top0(Def.blocks.plain(all, s, Cf.core(k, v)))), Nat.add(Nat.mul(64n, Least(List.length(&2, Word(8n), k), v)), 5256n)):
  def.side.top.le.go(s, all, k, v,
    total.both(Nv.Term.is_fun(v), Nv.Term.arity(v), Bw.Book.found(all), Nv.Sigs.of(all), Tab(Nt.Side.call{}, all, k, v), Tab(Nt.Side.tree{}, all, k, v), k, v))

def part.step.both(m: Maybe<Bk.Term>, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +acc: Nat,
  em: {Gh.bod(El.Book.get(all, k)) == m : Maybe<Bk.Term>},
  +eg: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  hacc: Le(Nat.mul(16n, acc), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)),
  ih: @+acc2: Nat -> Le(Nat.mul(16n, acc2), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)) ->
    K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
         Le(Nat.mul(16n, Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), acc2)),
            Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)))) ->
  K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)) ==
        Nat.add(Homes.w(all, Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
       Le(Nat.mul(16n, Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), acc)),
          Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n))):
  match m em eg:
    case None{} _ eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)) ==
              Nat.add(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)) : Nat},
             Le(Nat.mul(16n, Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), acc)),
                Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)))
      ih(acc, hacc)
    case Some{+v} em0 eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(Bd.Known.of(0n, all), s, d0)
      +eb : {bs_def == bs : List<&2, Fl.Block>} = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(z), bs_def, bs, eb),
          Pe.side(s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +rest_bs = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)
      +acc2 = Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), acc)
      +etop_acc : {acc2 == Nat.max(Blocks.top0(bs), acc) : Nat} =
        Equal.trans(Nat, acc2, Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), acc), Nat.max(Blocks.top0(bs), acc),
          Equal.cong(List<&2, Nt.Fun>, Nat, z => Lk.Bodies.top(Ls.Funs.bodies(z, Nil{}), acc), fs, Sl.Blocks.each(bs), ef),
          blocks.each.top(bs, acc))
      +hsize = book.get.size(all, k, v, em0)
      +ht_bs = def.side.top.le(s, all, k, v)
      +hacc2 : Le(Nat.mul(16n, acc2), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)) =
        (%Equal.sym(Nat, acc2, Nat.max(Blocks.top0(bs), acc), etop_acc) : Le(Nat.mul(16n, _), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n));
         mul16.max.le(Blocks.top0(bs), acc, Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n),
           Li.le([Blocks.top0(bs), Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(all)], [Li.F{Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}},
              Li.W{64n, Li.V{1n}, Li.V{2n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{2n}}, Li.C{5256n}}, (ht_bs, (hsize, {==}))),
           hacc))
      +hrest = ih(acc2, hacc2)
      +el_rest = K.p2.fst({St.Bodies.len(rest_bs) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
        Le(Nat.mul(16n, Lk.Bodies.top(rest_bs, acc2)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)), hrest)
      +ht_rest = K.p2.snd({St.Bodies.len(rest_bs) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
        Le(Nat.mul(16n, Lk.Bodies.top(rest_bs, acc2)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)), hrest)
      +el_fs : {St.Bodies.len(Ls.Funs.bodies(fs, Nil{})) == Side.w(all, s, d0) : Nat} =
        Equal.trans(Nat, St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{})), Side.w(all, s, d0),
          Equal.cong(List<&2, Nt.Fun>, Nat, z => St.Bodies.len(Ls.Funs.bodies(z, Nil{})), fs, Sl.Blocks.each(bs), ef),
          blocks.each.len(bs))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)) ==
              Nat.add(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)) : Nat},
             Le(Nat.mul(16n, Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), acc)),
                Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)))
      (Equal.trans(Nat, St.Bodies.len(Ls.Funs.bodies(fs, rest_bs)),
         Nat.add(St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), St.Bodies.len(rest_bs)),
         Nat.add(Nat.add(Side.w(all, s, d0), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)),
         funs.bodies.len(fs, rest_bs),
         Equal.trans(Nat, Nat.add(St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), St.Bodies.len(rest_bs)),
           Nat.add(Side.w(all, s, d0), Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base))),
           Nat.add(Nat.add(Side.w(all, s, d0), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)),
           (%Equal.sym(Nat, St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), Side.w(all, s, d0), el_fs) :
             {Nat.add(_, St.Bodies.len(rest_bs)) == Nat.add(Side.w(all, s, d0), Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base))) : Nat};
            Equal.cong(Nat, Nat, z => Nat.add(Side.w(all, s, d0), z), St.Bodies.len(rest_bs), Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)), el_rest)),
           Equal.sym(Nat, Nat.add(Nat.add(Side.w(all, s, d0), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)),
             Nat.add(Side.w(all, s, d0), Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base))),
             K.add.assoc(Side.w(all, s, d0), Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base))))),
       (%Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(fs, rest_bs), acc), Lk.Bodies.top(rest_bs, acc2), funs.bodies.top.step(fs, rest_bs, acc)) :
         Le(Nat.mul(16n, _), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)); ht_rest))

def parts.both(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +acc: Nat,
  hacc: Le(Nat.mul(16n, acc), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)),
  hbase: @+a0: Nat -> Le(Nat.mul(16n, a0), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n)) ->
    Le(Nat.mul(16n, Lk.Bodies.top(base, a0)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n))) ->
  K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)) ==
        Nat.add(Homes.w(all, hs, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
       Le(Nat.mul(16n, Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), acc)),
          Nat.add(Nat.mul(64n, Pg.Form.size.defs(all)), 5256n))):
  match hs:
    case Nil{}:
      ({==}, hbase(acc, hacc))
    case Con{Nt.Home.rt{}, +rest}:
      parts.both(all, rest, base, acc, hacc, hbase)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.step.both(Gh.bod(El.Book.get(all, k)), all, s, k, rest, base, acc, {==}, Cf.get(all, k), hacc,
        +acc2 => ha2 => parts.both(all, rest, base, acc2, ha2, hbase))

# Start, Runtime, Boot, Turn bounds (abstracting Rt.Layout and Regs8)
# -------------------------------------------------------------------

def bodies.len.eq(bs: List<&2, Cd.Body>) -> {St.Bodies.len(bs) == Rln.Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, Cd.Word32, ws), n),
        St.Bodies.len(rest), Rln.Bodies.len(rest), bodies.len.eq(rest))

def funs.both.by_rt(+fs: List<&2, Nt.Fun>,
  hw: Le(Rln.Funs.w(fs), 500n),
  ht: Le(Rto.Funs.top(fs, 0n), 16n)) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), 500n),
       Le(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), 0n), 16n)):
  +bs = Ls.Funs.bodies(fs, Nil{})
  ((%Equal.sym(Nat, St.Bodies.len(bs), Rln.Bodies.len(bs), bodies.len.eq(bs)) : Le(_, 500n);
    K.le.trans(Rln.Bodies.len(bs), Rln.Funs.w(fs), 500n, Rln.funs.w.le(fs), hw)),
   K.le.trans(Lk.Bodies.top(bs, 0n), Rto.Funs.top(fs, 0n), 16n, Rto.funs.top.le(fs, 0n, 0n, {==}), ht))

def start.both.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{})), 500n),
       Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{}), 0n), 16n)):
  match g:
    case Some{Nv.Sig.fun{+ar}}:
      funs.both.by_rt(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), Some{Nv.Sig.fun{ar}}))}})), {==}, {==})
    case Some{Nv.Sig.run{}}:
      funs.both.by_rt(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), Some{Nv.Sig.run{}}))}})), {==}, {==})
    case None{}:
      funs.both.by_rt(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), None{}))}})), {==}, {==})

def start.both(+ds: List<&2, Bk.Def>) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Nil{})), 500n),
       Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Nil{}), 0n), 16n)):
  start.both.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)),
    Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], Bd.Known.ifaces(Bd.Known.of(0n, ds)))))

def bodies.top.acc.max(bs: List<&2, Cd.Body>, +a: Nat) ->
  {Lk.Bodies.top(bs, a) == Nat.max(Lk.Bodies.top(bs, 0n), a) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, +n, _, _}, +rest}:
      +x = Lk.Bodies.top(rest, 0n)
      Equal.trans(Nat, Lk.Bodies.top(rest, Nat.max(n, a)), Nat.max(x, Nat.max(n, a)), Nat.max(Lk.Bodies.top(rest, Nat.max(n, 0n)), a),
        bodies.top.acc.max(rest, Nat.max(n, a)),
        (%Equal.sym(Nat, Lk.Bodies.top(rest, Nat.max(n, 0n)), Nat.max(x, Nat.max(n, 0n)), bodies.top.acc.max(rest, Nat.max(n, 0n))) :
          {Nat.max(x, Nat.max(n, a)) == Nat.max(_, a) : Nat};
         %Equal.sym(Nat, Nat.max(n, 0n), n, max.zero(n)) : {Nat.max(x, Nat.max(n, a)) == Nat.max(Nat.max(x, _), a) : Nat};
         Equal.sym(Nat, Nat.max(Nat.max(x, n), a), Nat.max(x, Nat.max(n, a)), max.assoc(x, n, a))))

def rt.len.le.of(+bs: List<&2, Cd.Body>, h: Le(Rln.Bodies.len(bs), 50000n)) -> Le(St.Bodies.len(bs), 50000n):
  %Equal.sym(Nat, St.Bodies.len(bs), Rln.Bodies.len(bs), bodies.len.eq(bs)) : Le(_, 50000n)
  h

def rt.len.le(+y: Rt.Layout) -> Le(St.Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 50000n):
  rt.len.le.of(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), Rln.rt.len.le(y))

def rt.top.le(+y: Rt.Layout) -> Le(Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 0n), 328n):
  Rto.rt.top.le(y)

def boot.len.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  Le(Body.len(Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)), 500n):
  match b:
    case True{}:
      body.len.from_rln(
        Cd.Out.body(Bool.pick(Cd.Out, True{},
          Lk.Pages.ask(0, m, n,
            Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
              Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
                Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
                  Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
          Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
            Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
              Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
                Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
          Lk.Fn.boot(), 0n),
        500n, St.boot.len.if(True{}, r0, r1, r2, r3, r4, r5, r6, m, n))
    case False{}:
      body.len.from_rln(
        Cd.Out.body(Bool.pick(Cd.Out, False{},
          Lk.Pages.ask(0, m, n,
            Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
              Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
                Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
                  Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
          Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
            Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
              Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
                Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
          Lk.Fn.boot(), 0n),
        500n, St.boot.len.if(False{}, r0, r1, r2, r3, r4, r5, r6, m, n))

def boot.len.le(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  Le(Body.len(Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)), 500n):
  boot.len.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def turn.len.le() -> Le(Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 500n):
  body.len.from_rln(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), 500n, St.turn.len.le())

def base.top.le(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +a0: Nat,
  hrst: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n),
  ha0: Le(Nat.mul(16n, a0), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n))) ->
  Le(Nat.mul(16n, Lk.Bodies.top(Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Nil{})), a0)),
     Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)):
  +sf = Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds)))
  +a1 = Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), a0)
  +hs = start.both(ds)
  +hst = K.p2.snd(Le(St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), 500n), Le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), 16n), hs)
  +ha1 : Le(Nat.mul(16n, a1), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)) =
    (%Equal.sym(Nat, a1, Nat.max(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), a0), bodies.top.acc.max(Ls.Funs.bodies(rs, Nil{}), a0)) :
      Le(Nat.mul(16n, _), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n));
     mul16.max.le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), a0, Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n),
       Li.le([Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Pg.Form.size.defs(ds)], [Li.W{16n, Li.V{0n}, Li.C{328n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hrst, {==})),
       ha0))
  %Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), a0), Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), a1), funs.bodies.top.step(rs, Ls.Funs.bodies(sf, Nil{}), a0)) :
    Le(Nat.mul(16n, _), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n))
  %Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), a1), Nat.max(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), a1), bodies.top.acc.max(Ls.Funs.bodies(sf, Nil{}), a1)) :
    Le(Nat.mul(16n, _), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n))
  mul16.max.le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), a1, Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n),
    Li.le([Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), Pg.Form.size.defs(ds)], [Li.W{16n, Li.V{0n}, Li.C{16n}}], Li.M{16n, Li.V{0n}}, Li.P{Li.M{64n, Li.V{1n}}, Li.C{5256n}}, (hst, {==})),
    ha1)

def add.le.r(k: Nat, +a: Nat, +b: Nat, h: Le(a, b)) -> Le(Nat.add(k, a), Nat.add(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      add.le.r(p, a, b, h)

def add.le.l(a: Nat, b: Nat, +k: Nat, h: Le(a, b)) -> Le(Nat.add(a, k), Nat.add(b, k)):
  match a b h:
    case 0n 0n _:
      K.le.refl(k)
    case 0n 1n+(+q) _:
      K.le.succ(k, Nat.add(q, k), add.le.l(0n, q, k, K.le.of_zero(q)))
    case 1n+p 0n e:
      K.ff(Le(1n+Nat.add(p, k), k), e)
    case 1n+p 1n+q e:
      add.le.l(p, q, k, e)

def le.const.base() -> Le(Nat.add(1005n, 50500n), 60000n):
  {==}

def source.len.combine.alg(+x0: Nat, +x1: Nat, +x2: Nat, +hw: Nat, +bbase: Nat, +m: Nat, +c1: Nat, +c2: Nat,
  h0: Le(x0, 500n), h1: Le(x1, 500n), h2: Le(x2, Nat.add(hw, bbase)),
  hm: Le(hw, m), hb: Le(bbase, c1), hc: Le(Nat.add(1005n, c1), c2)) ->
  Le(Nat.add(Nat.add(x0, Nat.add(x1, x2)), 5n), Nat.add(c2, m)):
  Li.le([x0, x1, x2, hw, bbase, m, c1, c2], [Li.F{Li.V{0n}, Li.C{500n}}, Li.F{Li.V{1n}, Li.C{500n}},
     Li.F{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}},
     Li.F{Li.V{3n}, Li.V{5n}},
     Li.F{Li.V{4n}, Li.V{6n}},
     Li.F{Li.P{Li.C{1005n}, Li.V{6n}}, Li.V{7n}}], Li.P{Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{5n}}, Li.P{Li.V{7n}, Li.V{5n}}, (h0, (h1, (h2, (hm, (hb, (hc, {==})))))))

def source.len.combine(+b_boot: Cd.Body, +b_turn: Cd.Body, +pb: List<&2, Cd.Body>, +hw: Nat, +bbase: Nat, +sz: Nat,
  hboot: Le(Body.len(b_boot), 500n), hturn: Le(Body.len(b_turn), 500n),
  el_pb: {St.Bodies.len(pb) == Nat.add(hw, bbase) : Nat},
  hw_le: Le(hw, Nat.mul(256n, sz)), hb_le: Le(bbase, 50500n)) ->
  Le(Nat.add(St.Bodies.len(Con{b_boot, Con{b_turn, pb}}), 5n), Nat.add(60000n, Nat.mul(256n, sz))):
  +e_all : {St.Bodies.len(Con{b_boot, Con{b_turn, pb}}) == Nat.add(Body.len(b_boot), Nat.add(Body.len(b_turn), St.Bodies.len(pb))) : Nat} =
    Equal.trans(Nat, St.Bodies.len(Con{b_boot, Con{b_turn, pb}}),
      Nat.add(Body.len(b_boot), St.Bodies.len(Con{b_turn, pb})),
      Nat.add(Body.len(b_boot), Nat.add(Body.len(b_turn), St.Bodies.len(pb))),
      body.len.con(b_boot, Con{b_turn, pb}),
      Equal.cong(Nat, Nat, z => Nat.add(Body.len(b_boot), z), St.Bodies.len(Con{b_turn, pb}), Nat.add(Body.len(b_turn), St.Bodies.len(pb)), body.len.con(b_turn, pb)))
  %Equal.sym(Nat, St.Bodies.len(Con{b_boot, Con{b_turn, pb}}), Nat.add(Body.len(b_boot), Nat.add(Body.len(b_turn), St.Bodies.len(pb))), e_all) :
    Le(Nat.add(_, 5n), Nat.add(60000n, Nat.mul(256n, sz)))
  source.len.combine.alg(Body.len(b_boot), Body.len(b_turn), St.Bodies.len(pb), hw, bbase, Nat.mul(256n, sz), 50500n, 60000n,
    hboot, hturn, le.eq(St.Bodies.len(pb), Nat.add(hw, bbase), el_pb), hw_le, hb_le, le.const.base())

def source.len.top.of(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  hboot: Le(Body.len(b_boot), 500n), hturn: Le(Body.len(b_turn), 500n),
  hrsw: Le(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n),
  hrst: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n)) ->
  K.P2(Le(Nat.add(St.Bodies.len(Con{b_boot, Con{b_turn,
            Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}}), 5n),
          Nat.add(60000n, Nat.mul(256n, Pg.Form.size.defs(ds)))),
       Le(Nat.mul(16n, Lk.Bodies.top(Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n)),
          Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n))):
  +sf = Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds)))
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))
  +pb = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds))), base)
  +hp = parts.both(ds, hs, base, 8n,
    Li.le([Pg.Form.size.defs(ds)], Nil{}, Li.C{128n}, Li.P{Li.M{64n, Li.V{0n}}, Li.C{5256n}}, {==}),
    +a0 => ha0 => base.top.le(rs, ds, a0, hrst, ha0))
  +el_pb = K.p2.fst({St.Bodies.len(pb) == Nat.add(Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base)) : Nat},
    Le(Nat.mul(16n, Lk.Bodies.top(pb, 8n)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)), hp)
  +ht_pb = K.p2.snd({St.Bodies.len(pb) == Nat.add(Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base)) : Nat},
    Le(Nat.mul(16n, Lk.Bodies.top(pb, 8n)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)), hp)
  +hstart = start.both(ds)
  +hsw = K.p2.fst(Le(St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), 500n), Le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), 16n), hstart)
  +el_base : {St.Bodies.len(base) == Nat.add(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{}))) : Nat} =
    funs.bodies.len(rs, Ls.Funs.bodies(sf, Nil{}))
  +hb_le : Le(St.Bodies.len(base), 50500n) =
    (%Equal.sym(Nat, St.Bodies.len(base), Nat.add(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{}))), el_base) : Le(_, 50500n);
     +h50k : Le(Nat.add(50000n, 500n), 50500n) =
       (%Equal.sym(Nat, U32.to_nat(50500), Nat.add(50000n, 500n), {==}) : Le(_, 50500n);
        %Equal.sym(Nat, U32.to_nat(50500), 50500n, {==}) : Le(U32.to_nat(50500), _);
        Q.le.nat(50500, 50500, {==}))
     Li.le([St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), 50000n, 50500n], [Li.F{Li.V{0n}, Li.V{2n}}, Li.F{Li.V{1n}, Li.C{500n}},
        Li.F{Li.P{Li.V{2n}, Li.C{500n}}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.V{3n}, (hrsw, (hsw, (h50k, {==})))))
  +hw_le : Le(Homes.w(ds, hs, Bd.Defs.of(ds)), Nat.mul(256n, Pg.Form.size.defs(ds))) =
    K.le.trans(Homes.w(ds, hs, Bd.Defs.of(ds)), Defs.w(ds, ds), Nat.mul(256n, Pg.Form.size.defs(ds)),
      homes.w.le(ds, ds, hs, once), defs.w.le(ds, ds))
  (source.len.combine(b_boot, b_turn, pb, Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base), Pg.Form.size.defs(ds),
     hboot, hturn, el_pb, hw_le, hb_le),
   ht_pb)

def source.len.top(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  K.P2(Le(Nat.add(St.Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
            Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
              Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}}), 5n),
          Nat.add(60000n, Nat.mul(256n, Pg.Form.size.defs(ds)))),
       Le(Nat.mul(16n, Lk.Bodies.top(Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n)),
          Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n))):
  source.len.top.of(Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Rt.Runtime.funs.of(y), ds, hs, once,
    boot.len.le(r0, r1, r2, r3, r4, r5, r6, pages), turn.len.le(), rt.len.le(y), rt.top.le(y))

def le.false.gt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Le(1n+b, a):
  match a b h:
    case 0n 0n e:
      K.ft(Le(1n, 0n), e)
    case 0n 1n+(+q) e:
      K.ft(Le(2n+q, 0n), e)
    case 1n+(+p) 0n _:
      K.le.of_zero(p)
    case 1n+p 1n+q e:
      le.false.gt(p, q, e)

def cancel16.le.if(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_le(a, b) == c : Bool}, h: Le(Nat.mul(16n, a), Nat.mul(16n, b))) -> Le(a, b):
  match c ec:
    case True{} e:
      e
    case False{} e:
      K.ff(Le(a, b),
        Li.le([a, b], [Li.W{16n, Li.P{Li.C{1n}, Li.V{1n}}, Li.V{0n}},
           Li.F{Li.M{16n, Li.V{0n}}, Li.M{16n, Li.V{1n}}}], Li.C{16n}, Li.C{0n}, (le.false.gt(a, b, e), (h, {==}))))

def cancel16.le(+a: Nat, +b: Nat, h: Le(Nat.mul(16n, a), Nat.mul(16n, b))) -> Le(a, b):
  cancel16.le.if(Nat.is_le(a, b), a, b, {==}, h)

def mul.le.r(k: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      {==}
    case 1n++p:
      Li.le([a, b, Nat.mul(p, a), Nat.mul(p, b)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (h, (mul.le.r(p, a, b, h), {==})))

def len.fit.of(+s: Nat, +x: Nat, +b: U32, +c: U32, +a: U32, +d: U32, +lim: U32,
  hs: Le(s, U32.to_nat(b)),
  hx: Le(x, Nat.add(60000n, Nat.mul(256n, s))),
  ea: {U32.to_nat(a) == 60000n : Nat},
  hmul: {Nat.mul(256n, U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hadd: {Nat.add(U32.to_nat(a), U32.to_nat(c)) == U32.to_nat(d) : Nat},
  hle: {U32.is_le(d, lim) == True{} : Bool}) ->
  Le(x, U32.to_nat(lim)):
  +hd : Le(Nat.add(60000n, Nat.mul(256n, U32.to_nat(b))), U32.to_nat(d)) =
    %ea : Le(Nat.add(_, Nat.mul(256n, U32.to_nat(b))), U32.to_nat(d))
    %Equal.sym(Nat, Nat.mul(256n, U32.to_nat(b)), U32.to_nat(c), hmul) : Le(Nat.add(U32.to_nat(a), _), U32.to_nat(d))
    le.eq(Nat.add(U32.to_nat(a), U32.to_nat(c)), U32.to_nat(d), hadd)
  +h1 = add.le.r(60000n, Nat.mul(256n, s), Nat.mul(256n, U32.to_nat(b)), mul.le.r(256n, s, U32.to_nat(b), hs))
  +h2 = K.le.trans(x, Nat.add(60000n, Nat.mul(256n, s)), Nat.add(60000n, Nat.mul(256n, U32.to_nat(b))), hx, h1)
  +h3 = K.le.trans(x, Nat.add(60000n, Nat.mul(256n, U32.to_nat(b))), U32.to_nat(d), h2, hd)
  K.le.trans(x, U32.to_nat(d), U32.to_nat(lim), h3, Q.le.nat(d, lim, hle))

def top.fit.of(+s: Nat, +t: Nat, +b: U32, +c: U32, +a: U32, +d: U32, +e: U32, +cap: U32,
  hs: Le(s, U32.to_nat(b)),
  ht: Le(Nat.mul(16n, t), Nat.add(Nat.mul(64n, s), 5256n)),
  ea: {U32.to_nat(a) == 5256n : Nat},
  hmul1: {Nat.mul(64n, U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hadd: {Nat.add(U32.to_nat(c), U32.to_nat(a)) == U32.to_nat(d) : Nat},
  hmul2: {Nat.mul(16n, U32.to_nat(cap)) == U32.to_nat(e) : Nat},
  hle: {U32.is_le(d, e) == True{} : Bool}) ->
  Le(t, U32.to_nat(cap)):
  +hd : Le(Nat.add(Nat.mul(64n, U32.to_nat(b)), 5256n), U32.to_nat(d)) =
    %ea : Le(Nat.add(Nat.mul(64n, U32.to_nat(b)), _), U32.to_nat(d))
    %Equal.sym(Nat, Nat.mul(64n, U32.to_nat(b)), U32.to_nat(c), hmul1) : Le(Nat.add(_, U32.to_nat(a)), U32.to_nat(d))
    le.eq(Nat.add(U32.to_nat(c), U32.to_nat(a)), U32.to_nat(d), hadd)
  +h1 = add.le.l(Nat.mul(64n, s), Nat.mul(64n, U32.to_nat(b)), 5256n, mul.le.r(64n, s, U32.to_nat(b), hs))
  +h2 = K.le.trans(Nat.mul(16n, t), Nat.add(Nat.mul(64n, s), 5256n), Nat.add(Nat.mul(64n, U32.to_nat(b)), 5256n), ht, h1)
  +h3 = K.le.trans(Nat.mul(16n, t), Nat.add(Nat.mul(64n, U32.to_nat(b)), 5256n), U32.to_nat(d), h2, hd)
  +h16 : Le(Nat.mul(16n, t), Nat.mul(16n, U32.to_nat(cap))) =
    %Equal.sym(Nat, Nat.mul(16n, U32.to_nat(cap)), U32.to_nat(e), hmul2) : Le(Nat.mul(16n, t), _)
    K.le.trans(Nat.mul(16n, t), U32.to_nat(d), U32.to_nat(e), h3, Q.le.nat(d, e, hle))
  cancel16.le(t, U32.to_nat(cap), h16)

# Section 6a: Places.distinct for plain-code programs (via Nu.DistinctKeys & Po.keys.to.places.distinct)
# ------------------------------------------------------------------------------------------------------

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

def Fun.fn(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{fn, _, _}:
      fn

def out.body.fn(o: Cd.Out, +f: Nt.Fn, +n: Nat) -> {Body.fn(Cd.Out.body(o, f, n)) == f : Nt.Fn}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def fun.body.fn(f: Nt.Fun) -> {Body.fn(Cd.Fun.body(f)) == Fun.fn(f) : Nt.Fn}:
  match f:
    case Nt.Fun{+fn, +n, +c}:
      out.body.fn(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), fn, n)

def Block.fn(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{fn, _, _, _}:
      fn

def gen.fun.fn(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> {Fun.fn(Sl.Gen.fun(g, f, n)) == f : Nt.Fn}:
  match g:
    case Sl.Gen{_, 0n}:
      {==}
    case Sl.Gen{_, 1n+_}:
      {==}

def block.fun.fn(b: Fl.Block) -> {Fun.fn(Sl.Block.fun(b)) == Block.fn(b) : Nt.Fn}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.fun.fn(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.fun.fn(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.fun.fn(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.fun.fn(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n)

def block.is_at.fn(b: Fl.Block, +fn: Nt.Fn, h: {Fl.Block.is_at(b, fn) == True{} : Bool}) -> {Nt.Fn.is_eq(Block.fn(b), fn) == True{} : Bool}:
  match b h:
    case Fl.Block{_, _, _, _} h0:
      h0

def fun.are_of.con(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat,
  h1: {Nt.Fn.is_eq(Fun.fn(f), Nt.Home.fn(h, u)) == True{} : Bool},
  h2: {Nt.Fun.are_of(rest, h, 1n+u) == True{} : Bool}) ->
  {Nt.Fun.are_of(Con{f, rest}, h, u) == True{} : Bool}:
  match f h1:
    case Nt.Fun{+fn, _, _} h10:
      K.and.i(Nt.Fn.is_eq(fn, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), h10, h2)

def blocks.each.are_of(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat,
  hof: {Fs.Blocks.are_of(bs, h, u) == True{} : Bool}) ->
  {Nt.Fun.are_of(Sl.Blocks.each(bs), h, u) == True{} : Bool}:
  match bs hof:
    case Nil{} _:
      {==}
    case Con{+b, +rest} +h0:
      +ha = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), h0)
      +hr = K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), h0)
      +e1 : {Nt.Fn.is_eq(Fun.fn(Sl.Block.fun(b)), Nt.Home.fn(h, u)) == True{} : Bool} =
        (%Equal.sym(Nt.Fn, Fun.fn(Sl.Block.fun(b)), Block.fn(b), block.fun.fn(b)) : {Nt.Fn.is_eq(_, Nt.Home.fn(h, u)) == True{} : Bool};
         block.is_at.fn(b, Nt.Home.fn(h, u), ha))
      fun.are_of.con(Sl.Block.fun(b), Sl.Blocks.each(rest), h, u, e1, blocks.each.are_of(rest, h, 1n+u, hr))

def blocks.each.len.eq(bs: List<&2, Fl.Block>) -> {List.length(&2, Nt.Fun, Sl.Blocks.each(bs)) == List.length(&2, Fl.Block, bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nt.Fun, Sl.Blocks.each(rest)), List.length(&2, Fl.Block, rest), blocks.each.len.eq(rest))

def fc2.len.eq(bs: List<&2, Fl.Block>) -> {Fc2.Len(bs) == List.length(&2, Fl.Block, bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Fc2.Len(rest), List.length(&2, Fl.Block, rest), fc2.len.eq(rest))

def code.funs.with(fd: Bool, +c: Cd0.Code) -> {Ff.Code.funs(Who.Code.with(fd, c)) == Ff.Code.funs(c) : Nat}:
  match fd:
    case True{}:
      Who.code.funs.whole(c)
    case False{}:
      {==}

def wait.le2(ds: List<&2, Nv.Pend>) -> Le(Fr.Wait(ds), 2n):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def body.funs.le(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Nv.Pend>) ->
  Le(Ff.Code.funs(Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))), 1n+Pg.Form.size.term(v)):
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds)
  +c = Nv.Out.code(o)
  +f = Ff.Code.funs(c)
  +b = Plb.out.code(o, ds, Plb.Names(v), Ft.Cap(v), Ft.term(sg, v, Nil{}, Some{k}, None{}, ds, Plb.Names(v), Plb.names.quans(v), Plb.names.only(v)))
  +h1 : Le(1n+Nat.add(f, f), Nat.add(Fr.Wait(ds), Ft.Cap(v))) =
    K.p2.snd(Ff.Code.only(c, Plb.Names(v)), Le(1n+Nat.add(f, f), Nat.add(Fr.Wait(ds), Ft.Cap(v))), b)
  +h2 : Le(Nat.add(Ft.Cap(v), Fm.Double(Fm.Arms(v))), Pg.Form.size.term(v)) = Fm.cap(v)
  Li.le([f, Fr.Wait(ds), Ft.Cap(v), Fm.Arms(v), Pg.Form.size.term(v)], [Li.F{Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{0n}}}, Li.P{Li.V{1n}, Li.V{2n}}},
     Li.F{Li.V{1n}, Li.C{2n}},
     Li.F{Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.V{3n}}}, Li.V{4n}}], Li.V{0n}, Li.P{Li.C{1n}, Li.V{4n}}, (h1, (wait.le2(ds), (h2, {==}))))

def fun.args.len.le(+d: Bool, r: Maybe<&2, List<&2, Bool>>) -> Le(List.length(&2, Bool, Fc.Flags.first(d, r)), 19n):
  match r:
    case Some{Con{_, +ds}}:
      K.p2.fst(Le(List.length(&2, Bool, Fc.Flags.take(18n, ds)), 18n), Le(List.length(&2, Bool, Fc.Flags.take(18n, ds)), List.length(&2, Bool, ds)), take.few(18n, ds))
    case Some{Nil{}}:
      {==}
    case None{}:
      {==}

def fun.side.len.le(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Nat) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(True{}, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)))),
     Nat.add(19n, Pg.Form.size.term(v))):
  match s:
    case Nt.Side.call{}:
      +dead = Nv.Term.is_dead_fun(v)
      +ds = Fc.Def.args(True{}, v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.call(ns, ds, _)), Nat.add(19n, Pg.Form.size.term(v)))
      Li.le([Pg.Form.size.term(v)], Nil{}, Li.C{1n}, Li.P{Li.C{19n}, Li.V{0n}}, {==})
    case Nt.Side.value{}:
      +dead = Nv.Term.is_dead_fun(v)
      +ds = Fc.Def.args(True{}, v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.value(ds, _)), Nat.add(19n, Pg.Form.size.term(v)))
      +el = Equal.trans(Nat, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), Fc2.Len(Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Bool, ds),
        Equal.sym(Nat, Fc2.Len(Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), fc2.len.eq(Fa.Vals.blocks(ds, k, 0n, ds))),
        Fd.value.len(ds, k, 0n, ds))
      %Equal.sym(Nat, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Bool, ds), el) :
        Le(_, Nat.add(19n, Pg.Form.size.term(v)))
      Li.le([List.length(&2, Bool, ds), Pg.Form.size.term(v)], [Li.F{Li.V{0n}, Li.C{19n}}], Li.V{0n}, Li.P{Li.C{19n}, Li.V{1n}}, (fun.args.len.le(dead, Fc.Term.flags(v)), {==}))
    case Nt.Side.tree{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.tree(ns, _)), Nat.add(19n, Pg.Form.size.term(v)))
      +oc = Plb.code.only.with(fd, c0, Plb.Names(v), Plb.body.only(sg, k, v, [Nv.Pend.arg{False{}}]))
      +h1 : Le(Fc2.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, Ff.Code.funs(w))) =
        K.p2.snd(Fs2.Blocks.only(Fa.Def.tree(ns, dw), Plb.Names(v)), Le(Fc2.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, Ff.Code.funs(w))),
          Fd.tree(ns, k, dead, w, Plb.Names(v), Plb.names.quans(v), oc))
      +h2 = body.funs.le(sg, k, v, [Nv.Pend.arg{False{}}])
      %fc2.len.eq(Fa.Def.tree(ns, dw)) : Le(_, Nat.add(19n, Pg.Form.size.term(v)))
      Li.le([Fc2.Len(Fa.Def.tree(ns, dw)), Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), Pg.Form.size.term(v)], [Li.F{Li.V{0n}, Li.P{Li.C{4n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.V{2n}},
         Li.F{Li.V{2n}, Li.P{Li.C{1n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.C{19n}, Li.V{3n}}, (h1, (le.eq(Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), code.funs.with(fd, c0)), (h2, {==}))))

def run.side.len.le(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(False{}, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)))),
     Nat.add(19n, Pg.Form.size.term(v))):
  match s:
    case Nt.Side.call{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.call(ns, Nil{}, _)), Nat.add(19n, Pg.Form.size.term(v)))
      +oc = Plb.code.only.with(fd, c0, Plb.Names(v), Plb.body.only(sg, k, v, Nil{}))
      +h1 : Le(Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+Ff.Code.funs(w)) =
        K.p2.snd(Fs2.Blocks.only(Fa.Def.call(ns, Nil{}, dw), Plb.Names(v)), Le(Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+Ff.Code.funs(w)),
          Fd.run(ns, k, w, Plb.Names(v), oc))
      +h2 = body.funs.le(sg, k, v, Nil{})
      %fc2.len.eq(Fa.Def.call(ns, Nil{}, dw)) : Le(_, Nat.add(19n, Pg.Form.size.term(v)))
      Li.le([Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), Pg.Form.size.term(v)], [Li.F{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}},
         Li.F{Li.V{1n}, Li.V{2n}},
         Li.F{Li.V{2n}, Li.P{Li.C{1n}, Li.V{3n}}}], Li.V{0n}, Li.P{Li.C{19n}, Li.V{3n}}, (h1, (le.eq(Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), code.funs.with(fd, c0)), (h2, {==}))))
    case Nt.Side.value{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.value(Nil{}, _)), Nat.add(19n, Pg.Form.size.term(v)))
      {==}
    case Nt.Side.tree{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.tree(ns, _)), Nat.add(19n, Pg.Form.size.term(v)))
      {==}

def def.blocks.len.of(takes: Bool, a: Maybe<&2, Nat>, +s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v)))),
     Nat.add(19n, Pg.Form.size.term(v))):
  match takes a:
    case True{} Some{1n+(+m)}:
      fun.side.len.le(s, fd, sg, ns, k, v, Nat.min(1n+m, Nv.Sig.limit()))
    case True{} Some{0n}:
      fun.side.len.le(s, fd, sg, ns, k, v, 1n)
    case True{} None{}:
      fun.side.len.le(s, fd, sg, ns, k, v, 1n)
    case False{} _:
      run.side.len.le(s, fd, sg, ns, k, v)

def def.blocks.len.le(+all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(List.length(&2, Fl.Block, Def.blocks.plain(all, s, Cf.core(k, v))), Nat.add(19n, Pg.Form.size.term(v))):
  def.blocks.len.of(Nv.Term.is_fun(v), Nv.Term.arity(v), s, Bw.Book.found(all), Nv.Sigs.of(all), Tab(s, all, k, v), k, v)

# DistinctKeys over Nt.Fun.are_of lists and full All(regs, bs)
# -------------------------------------------------------------

def AllValid(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Nu.Fn.valid(f) == True{} : Bool}, AllValid(rest))

def HomeAbsent(bs: List<&2, Cd.Body>, +h: Nt.Home) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Nt.Home.is_eq(Bp.Fn.home(f), h) == False{} : Bool}, HomeAbsent(rest, h))

def RtLt(bs: List<&2, Cd.Body>, +bound: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{Nt.Fn.rt{u}, _, _, _}, rest}:
      K.P2({Nat.is_lt(u, bound) == True{} : Bool}, RtLt(rest, bound))
    case Con{Cd.Body{Nt.Fn.def{_, _, _}, _, _, _}, rest}:
      RtLt(rest, bound)

def RtGe(bs: List<&2, Cd.Body>, +bound: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{Nt.Fn.rt{u}, _, _, _}, rest}:
      K.P2(Le(bound, u), RtGe(rest, bound))
    case Con{Cd.Body{Nt.Fn.def{_, _, _}, _, _, _}, rest}:
      RtGe(rest, bound)

def fn.eq.home(+f1: Nt.Fn, +f2: Nt.Fn, e: {f1 == f2 : Nt.Fn}) -> {Bp.Fn.home(f1) == Bp.Fn.home(f2) : Nt.Home}:
  Equal.cong(Nt.Fn, Nt.Home, f => Bp.Fn.home(f), f1, f2, e)

def FnIdx(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{_, _, u}:
      u
    case Nt.Fn.rt{u}:
      u

def fn.ne.of.home(+f1: Nt.Fn, +f2: Nt.Fn, hne: {Nt.Home.is_eq(Bp.Fn.home(f1), Bp.Fn.home(f2)) == False{} : Bool}) ->
  {f1 != f2 : Nt.Fn}:
  eq => K.ft(Empty, Equal.trans(Bool, True{}, Nt.Home.is_eq(Bp.Fn.home(f1), Bp.Fn.home(f2)), False{},
    Equal.sym(Bool, Nt.Home.is_eq(Bp.Fn.home(f1), Bp.Fn.home(f2)), True{},
      (%fn.eq.home(f1, f2, eq) : {Nt.Home.is_eq(Bp.Fn.home(f1), _) == True{} : Bool}; We.home.refl(Bp.Fn.home(f1)))), hne))

def fn.ne.of.lt(+f1: Nt.Fn, +f2: Nt.Fn, hlt: {Nat.is_lt(FnIdx(f1), FnIdx(f2)) == True{} : Bool}) ->
  {f1 != f2 : Nt.Fn}:
  eq => K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(FnIdx(f1), FnIdx(f2)), False{},
    Equal.sym(Bool, Nat.is_eq(FnIdx(f1), FnIdx(f2)), True{},
      (%Equal.cong(Nt.Fn, Nat, f => FnIdx(f), f1, f2, eq) : {Nat.is_eq(FnIdx(f1), _) == True{} : Bool}; K.eq.refl(FnIdx(f1)))),
    K.lt.ne(FnIdx(f1), FnIdx(f2), hlt)))

def fn.eq.of_is_eq(f1: Nt.Fn, f2: Nt.Fn, e: {Nt.Fn.is_eq(f1, f2) == True{} : Bool}) -> {f1 == f2 : Nt.Fn}:
  match f1 f2 e:
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} h:
      Equal.cong(Nat, Nt.Fn, u => Nt.Fn.rt{u}, u1, u2, K.eq.nat(u1, u2, h))
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} +h:
      +hsk = K.and.l(Bool.and(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2)), Nat.is_eq(u1, u2), h)
      +es = We.side.eq(s1, s2, K.and.l(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2), hsk))
      +ek = Np.name.eq(k1, k2, K.and.r(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2), hsk))
      +eu = K.eq.nat(u1, u2, K.and.r(Bool.and(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2)), Nat.is_eq(u1, u2), h))
      %Equal.sym(Nt.Side, s1, s2, es) : {Nt.Fn.def{_, k1, u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}
      %Equal.sym(List<&2, Word(8n)>, k1, k2, ek) : {Nt.Fn.def{s2, _, u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}
      Equal.cong(Nat, Nt.Fn, u => Nt.Fn.def{s2, k2, u}, u1, u2, eu)
    case Nt.Fn.rt{_} Nt.Fn.def{_, _, _} h:
      K.ff({f1 == f2 : Nt.Fn}, h)
    case Nt.Fn.def{_, _, _} Nt.Fn.rt{_} h:
      K.ff({f1 == f2 : Nt.Fn}, h)

def home.fn.home(h: Nt.Home, +u: Nat) -> {Bp.Fn.home(Nt.Home.fn(h, u)) == h : Nt.Home}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, _}:
      {==}

def home.fn.idx(h: Nt.Home, +u: Nat) -> {FnIdx(Nt.Home.fn(h, u)) == u : Nat}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, _}:
      {==}

def home.fn.valid(h: Nt.Home, +u: Nat, hf: {N.fits(24n, u) == True{} : Bool}) -> {Nu.Fn.valid(Nt.Home.fn(h, u)) == True{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      hf
    case Nt.Home.def{_, _}:
      hf

def key_absent.of.home(bs: List<&2, Cd.Body>, +f: Nt.Fn,
  +hfv: {Nu.Fn.valid(f) == True{} : Bool},
  hv: AllValid(bs), ha: HomeAbsent(bs, Bp.Fn.home(f))) -> Nu.KeyAbsent(bs, Lk.Fn.key(f)):
  match bs hv ha:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{+g, _, _, _}, +rest} Tuple{+hgv, hv_r} Tuple{+hne, ha_r}:
      (Nu.fn.key.ne(f, g, hfv, hgv,
         fn.ne.of.home(f, g, We.home.ne(Bp.Fn.home(g), Bp.Fn.home(f), Nt.Home.is_eq(Bp.Fn.home(f), Bp.Fn.home(g)), {==}, hne))),
       key_absent.of.home(rest, f, hfv, hv_r, ha_r))

def key_absent.of.rt_lt(bs: List<&2, Cd.Body>, +u: Nat, +bound: Nat,
  +hfv: {N.fits(24n, u) == True{} : Bool}, +hle: Le(bound, u),
  hv: AllValid(bs), hrt: RtLt(bs, bound)) -> Nu.KeyAbsent(bs, Lk.Fn.key(Nt.Fn.rt{u})):
  match bs hv hrt:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{Nt.Fn.rt{+v}, _, _, _}, +rest} Tuple{+hgv, hv_r} Tuple{+hlt, hrt_r}:
      +hvlt : {Nat.is_lt(v, u) == True{} : Bool} = K.lt.le.lt(v, bound, u, hlt, hle)
      hne : {Nt.Fn.rt{u} != Nt.Fn.rt{v} : Nt.Fn} =
        eq => fn.ne.of.lt(Nt.Fn.rt{v}, Nt.Fn.rt{u}, hvlt)(Equal.sym(Nt.Fn, Nt.Fn.rt{u}, Nt.Fn.rt{v}, eq))
      (Nu.fn.key.ne(Nt.Fn.rt{u}, Nt.Fn.rt{v}, hfv, hgv, hne),
       key_absent.of.rt_lt(rest, u, bound, hfv, hle, hv_r, hrt_r))
    case Con{Cd.Body{Nt.Fn.def{+s, +k, +v}, _, _, _}, +rest} Tuple{+hgv, hv_r} hrt_r:
      (Nu.fn.key.ne(Nt.Fn.rt{u}, Nt.Fn.def{s, k, v}, hfv, hgv, fn.ne.of.home(Nt.Fn.rt{u}, Nt.Fn.def{s, k, v}, {==})),
       key_absent.of.rt_lt(rest, u, bound, hfv, hle, hv_r, hrt_r))

def key_absent.of.rt_ge(bs: List<&2, Cd.Body>, +u: Nat, +bound: Nat,
  +hfv: {N.fits(24n, u) == True{} : Bool}, +hlt: {Nat.is_lt(u, bound) == True{} : Bool},
  hv: AllValid(bs), hrt: RtGe(bs, bound)) -> Nu.KeyAbsent(bs, Lk.Fn.key(Nt.Fn.rt{u})):
  match bs hv hrt:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{Nt.Fn.rt{+v}, _, _, _}, +rest} Tuple{+hgv, hv_r} Tuple{+hge, hrt_r}:
      (Nu.fn.key.ne(Nt.Fn.rt{u}, Nt.Fn.rt{v}, hfv, hgv, fn.ne.of.lt(Nt.Fn.rt{u}, Nt.Fn.rt{v}, K.lt.le.lt(u, bound, v, hlt, hge))),
       key_absent.of.rt_ge(rest, u, bound, hfv, hlt, hv_r, hrt_r))
    case Con{Cd.Body{Nt.Fn.def{+s, +k, +v}, _, _, _}, +rest} Tuple{+hgv, hv_r} hrt_r:
      (Nu.fn.key.ne(Nt.Fn.rt{u}, Nt.Fn.def{s, k, v}, hfv, hgv, fn.ne.of.home(Nt.Fn.rt{u}, Nt.Fn.def{s, k, v}, {==})),
       key_absent.of.rt_ge(rest, u, bound, hfv, hlt, hv_r, hrt_r))

def ka.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +k: List<&2, Word(8n)>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  hne: {Sd.Name.is_eq(k, Lk.Fn.key(f0)) == False{} : Bool},
  hrest: Nu.KeyAbsent(rest, k)) -> Nu.KeyAbsent(Con{b, rest}, k):
  match b ef:
    case Cd.Body{+bf, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, bf, f0, ef0) : {Sd.Name.is_eq(k, Lk.Fn.key(_)) == False{} : Bool}; hne), hrest)

def dk.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  hka: Nu.KeyAbsent(rest, Lk.Fn.key(f0)),
  hdk: Nu.DistinctKeys(rest),
  hval: {Nu.Fn.valid(f0) == True{} : Bool},
  hv: AllValid(rest)) -> K.P2(Nu.DistinctKeys(Con{b, rest}), AllValid(Con{b, rest})):
  match b ef:
    case Cd.Body{+bf, _, _, _} +ef0:
      (((%Equal.sym(Nt.Fn, bf, f0, ef0) : Nu.KeyAbsent(rest, Lk.Fn.key(_)); hka), hdk),
       ((%Equal.sym(Nt.Fn, bf, f0, ef0) : {Nu.Fn.valid(_) == True{} : Bool}; hval), hv))

def ha.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +f0: Nt.Fn, +h2: Nt.Home,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  hne: {Nt.Home.is_eq(Bp.Fn.home(f0), h2) == False{} : Bool},
  hrest: HomeAbsent(rest, h2)) -> HomeAbsent(Con{b, rest}, h2):
  match b ef:
    case Cd.Body{+bf, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, bf, f0, ef0) : {Nt.Home.is_eq(Bp.Fn.home(_), h2) == False{} : Bool}; hne), hrest)

def rt_lt.con.rt(b: Cd.Body, +rest: List<&2, Cd.Body>, +u: Nat, +bound: Nat,
  ef: {Body.fn(b) == Nt.Fn.rt{u} : Nt.Fn},
  hlt: {Nat.is_lt(u, bound) == True{} : Bool},
  hrest: RtLt(rest, bound)) -> RtLt(Con{b, rest}, bound):
  match b ef:
    case Cd.Body{Nt.Fn.rt{+x}, _, _, _} ef0:
      +ex : {x == u : Nat} = Equal.cong(Nt.Fn, Nat, f => FnIdx(f), Nt.Fn.rt{x}, Nt.Fn.rt{u}, ef0)
      ((%Equal.sym(Nat, x, u, ex) : {Nat.is_lt(_, bound) == True{} : Bool}; hlt), hrest)
    case Cd.Body{Nt.Fn.def{_, _, _}, _, _, _} _:
      hrest

def rt_lt.con.def(b: Cd.Body, +rest: List<&2, Cd.Body>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +bound: Nat,
  ef: {Body.fn(b) == Nt.Fn.def{s, k, u} : Nt.Fn},
  hrest: RtLt(rest, bound)) -> RtLt(Con{b, rest}, bound):
  match b ef:
    case Cd.Body{Nt.Fn.def{_, _, _}, _, _, _} _:
      hrest
    case Cd.Body{Nt.Fn.rt{+x}, _, _, _} ef0:
      Empty.absurd(K.P2({Nat.is_lt(x, bound) == True{} : Bool}, RtLt(rest, bound)), fn.ne.of.home(Nt.Fn.rt{x}, Nt.Fn.def{s, k, u}, {==})(ef0))

def rt_ge.con.rt(b: Cd.Body, +rest: List<&2, Cd.Body>, +u: Nat, +bound: Nat,
  ef: {Body.fn(b) == Nt.Fn.rt{u} : Nt.Fn},
  hge: Le(bound, u),
  hrest: RtGe(rest, bound)) -> RtGe(Con{b, rest}, bound):
  match b ef:
    case Cd.Body{Nt.Fn.rt{+x}, _, _, _} ef0:
      +ex : {x == u : Nat} = Equal.cong(Nt.Fn, Nat, f => FnIdx(f), Nt.Fn.rt{x}, Nt.Fn.rt{u}, ef0)
      ((%Equal.sym(Nat, x, u, ex) : Le(bound, _); hge), hrest)
    case Cd.Body{Nt.Fn.def{_, _, _}, _, _, _} _:
      hrest

def fun.head.eq(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat,
  h0: {Nt.Fun.are_of(Con{f, rest}, h, u) == True{} : Bool}) ->
  K.P2({Fun.fn(f) == Nt.Home.fn(h, u) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u) == True{} : Bool}):
  match f h0:
    case Nt.Fun{+fn, _, _} +h1:
      (fn.eq.of_is_eq(fn, Nt.Home.fn(h, u), K.and.l(Nt.Fn.is_eq(fn, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), h1)),
       K.and.r(Nt.Fn.is_eq(fn, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), h1))

def funs.are_of.key_absent_lt(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u0: Nat, +u1: Nat, +lim: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, h, u1) == True{} : Bool},
  +hlt: {Nat.is_lt(u0, u1) == True{} : Bool},
  +hfit_u0: {N.fits(24n, u0) == True{} : Bool},
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool},
  +hbound: Le(Nat.add(u1, List.length(&2, Nt.Fun, fs)), lim),
  hbase: Nu.KeyAbsent(base, Lk.Fn.key(Nt.Home.fn(h, u0)))) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, base), Lk.Fn.key(Nt.Home.fn(h, u0))):
  match fs hof hbound:
    case Nil{} _ _:
      hbase
    case Con{+f, +rest} +h0 hb0:
      +hh = fun.head.eq(f, rest, h, u1, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Home.fn(h, u1) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u1) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Home.fn(h, u1) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u1) == True{} : Bool}, hh)
      +hfit_u1 : {N.fits(24n, u1) == True{} : Bool} =
        N.fits.le(24n, u1, lim,
          Li.le([u1, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hb0, {==})), hfit_lim)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Home.fn(h, u1) : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Home.fn(h, u1), fun.body.fn(f), heq_fn)
      +hb1 : Le(Nat.add(1n+u1, List.length(&2, Nt.Fun, rest)), lim) =
        Li.le([u1, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.V{2n}, (hb0, {==}))
      hne_u : {Nt.Home.fn(h, u0) != Nt.Home.fn(h, u1) : Nt.Fn} =
        fn.ne.of.lt(Nt.Home.fn(h, u0), Nt.Home.fn(h, u1),
          (%Equal.sym(Nat, FnIdx(Nt.Home.fn(h, u0)), u0, home.fn.idx(h, u0)) : {Nat.is_lt(_, FnIdx(Nt.Home.fn(h, u1))) == True{} : Bool};
           %Equal.sym(Nat, FnIdx(Nt.Home.fn(h, u1)), u1, home.fn.idx(h, u1)) : {Nat.is_lt(u0, _) == True{} : Bool}; hlt))
      +hkne = Nu.fn.key.ne(Nt.Home.fn(h, u0), Nt.Home.fn(h, u1), home.fn.valid(h, u0, hfit_u0), home.fn.valid(h, u1, hfit_u1), hne_u)
      ka.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), Lk.Fn.key(Nt.Home.fn(h, u0)), Nt.Home.fn(h, u1), ef, hkne,
        funs.are_of.key_absent_lt(rest, h, u0, 1n+u1, lim, base, hr, K.lt.succ(u0, u1, hlt), hfit_u0, hfit_lim, hb1, hbase))

def funs.are_of.distinct.home(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u0: Nat, +lim: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, h, u0) == True{} : Bool},
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool},
  +hbound: Le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), lim),
  hdk: Nu.DistinctKeys(base),
  +hv: AllValid(base),
  +hha: HomeAbsent(base, h)) ->
  K.P2(Nu.DistinctKeys(Ls.Funs.bodies(fs, base)), AllValid(Ls.Funs.bodies(fs, base))):
  match fs hof hbound:
    case Nil{} _ _:
      (hdk, hv)
    case Con{+f, +rest} +h0 hb0:
      +hh = fun.head.eq(f, rest, h, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Home.fn(h, u0) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Home.fn(h, u0) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u0) == True{} : Bool}, hh)
      +hfit_u0 : {N.fits(24n, u0) == True{} : Bool} =
        N.fits.le(24n, u0, lim,
          Li.le([u0, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hb0, {==})), hfit_lim)
      +hb1 : Le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), lim) =
        Li.le([u0, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.V{2n}, (hb0, {==}))
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Home.fn(h, u0) : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Home.fn(h, u0), fun.body.fn(f), heq_fn)
      +hrec = funs.are_of.distinct.home(rest, h, 1n+u0, lim, base, hr, hfit_lim, hb1, hdk, hv, hha)
      +hdk_r = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hv_r = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hval0 = home.fn.valid(h, u0, hfit_u0)
      +hbase_ka : Nu.KeyAbsent(base, Lk.Fn.key(Nt.Home.fn(h, u0))) =
        key_absent.of.home(base, Nt.Home.fn(h, u0), hval0, hv,
          (%Equal.sym(Nt.Home, Bp.Fn.home(Nt.Home.fn(h, u0)), h, home.fn.home(h, u0)) : HomeAbsent(base, _); hha))
      +hka = funs.are_of.key_absent_lt(rest, h, u0, 1n+u0, lim, base, hr, K.le.lt(u0, 1n+u0, K.le.refl(1n+u0)), hfit_u0, hfit_lim, hb1, hbase_ka)
      dk.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), Nt.Home.fn(h, u0), ef, hka, hdk_r, hval0, hv_r)

def funs.are_of.distinct.rt_ge(fs: List<&2, Nt.Fun>, +u0: Nat, +lim: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool},
  +hbound: Le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), lim),
  hdk: Nu.DistinctKeys(base),
  +hv: AllValid(base),
  +hge: RtGe(base, lim)) ->
  K.P2(Nu.DistinctKeys(Ls.Funs.bodies(fs, base)), AllValid(Ls.Funs.bodies(fs, base))):
  match fs hof hbound:
    case Nil{} _ _:
      (hdk, hv)
    case Con{+f, +rest} +h0 hb0:
      +hh = fun.head.eq(f, rest, Nt.Home.rt{}, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hfit_u0 : {N.fits(24n, u0) == True{} : Bool} =
        N.fits.le(24n, u0, lim,
          Li.le([u0, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (hb0, {==})), hfit_lim)
      +hb1 : Le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), lim) =
        Li.le([u0, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.V{2n}, (hb0, {==}))
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Fn.rt{u0} : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn)
      +hrec = funs.are_of.distinct.rt_ge(rest, 1n+u0, lim, base, hr, hfit_lim, hb1, hdk, hv, hge)
      +hdk_r = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hv_r = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hlt0 : {Nat.is_lt(u0, lim) == True{} : Bool} =
        K.le.lt(u0, lim, Li.le([u0, List.length(&2, Nt.Fun, rest), lim], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hb0, {==})))
      +hbase_ka = key_absent.of.rt_ge(base, u0, lim, hfit_u0, hlt0, hv, hge)
      +hka = funs.are_of.key_absent_lt(rest, Nt.Home.rt{}, u0, 1n+u0, lim, base, hr, K.le.lt(u0, 1n+u0, K.le.refl(1n+u0)), hfit_u0, hfit_lim, hb1, hbase_ka)
      dk.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), Nt.Fn.rt{u0}, ef, hka, hdk_r, hfit_u0, hv_r)

def funs.are_of.home_absent(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u0: Nat, +h2: Nt.Home, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, h, u0) == True{} : Bool},
  +hne: {Nt.Home.is_eq(h, h2) == False{} : Bool},
  hbase: HomeAbsent(base, h2)) -> HomeAbsent(Ls.Funs.bodies(fs, base), h2):
  match fs hof:
    case Nil{} _:
      hbase
    case Con{+f, +rest} +h0:
      +hh = fun.head.eq(f, rest, h, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Home.fn(h, u0) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Home.fn(h, u0) : Nt.Fn}, {Nt.Fun.are_of(rest, h, 1n+u0) == True{} : Bool}, hh)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Home.fn(h, u0) : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Home.fn(h, u0), fun.body.fn(f), heq_fn)
      +hne0 : {Nt.Home.is_eq(Bp.Fn.home(Nt.Home.fn(h, u0)), h2) == False{} : Bool} =
        (%Equal.sym(Nt.Home, Bp.Fn.home(Nt.Home.fn(h, u0)), h, home.fn.home(h, u0)) : {Nt.Home.is_eq(_, h2) == False{} : Bool}; hne)
      ha.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), Nt.Home.fn(h, u0), h2, ef, hne0,
        funs.are_of.home_absent(rest, h, 1n+u0, h2, base, hr, hne, hbase))

def funs.are_of.rt_lt.rt(fs: List<&2, Nt.Fun>, +u0: Nat, +bound: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: Le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), bound),
  hbase: RtLt(base, bound)) -> RtLt(Ls.Funs.bodies(fs, base), bound):
  match fs hof hle:
    case Nil{} _ _:
      hbase
    case Con{+f, +rest} +h0 hb0:
      +hh = fun.head.eq(f, rest, Nt.Home.rt{}, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Fn.rt{u0} : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn)
      +hb1 : Le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), bound) =
        Li.le([u0, List.length(&2, Nt.Fun, rest), bound], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.V{2n}, (hb0, {==}))
      +hlt0 : {Nat.is_lt(u0, bound) == True{} : Bool} =
        K.le.lt(u0, bound, Li.le([u0, List.length(&2, Nt.Fun, rest), bound], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}}, Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hb0, {==})))
      rt_lt.con.rt(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), u0, bound, ef, hlt0,
        funs.are_of.rt_lt.rt(rest, 1n+u0, bound, base, hr, hb1, hbase))

def funs.are_of.rt_ge.rt(fs: List<&2, Nt.Fun>, +u0: Nat, +bound: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hge: Le(bound, u0),
  hbase: RtGe(base, bound)) -> RtGe(Ls.Funs.bodies(fs, base), bound):
  match fs hof:
    case Nil{} _:
      hbase
    case Con{+f, +rest} +h0:
      +hh = fun.head.eq(f, rest, Nt.Home.rt{}, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Fn.rt{u0} : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn)
      rt_ge.con.rt(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), u0, bound, ef, hge,
        funs.are_of.rt_ge.rt(rest, 1n+u0, bound, base, hr, K.le.succ(bound, u0, hge), hbase))

def funs.are_of.rt_lt.def(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u0: Nat, +bound: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.def{s, k}, u0) == True{} : Bool},
  hbase: RtLt(base, bound)) -> RtLt(Ls.Funs.bodies(fs, base), bound):
  match fs hof:
    case Nil{} _:
      hbase
    case Con{+f, +rest} +h0:
      +hh = fun.head.eq(f, rest, Nt.Home.def{s, k}, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Fn.def{s, k, u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.def{s, k}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.def{s, k, u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.def{s, k}, 1n+u0) == True{} : Bool}, hh)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Fn.def{s, k, u0} : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.def{s, k, u0}, fun.body.fn(f), heq_fn)
      rt_lt.con.def(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), s, k, u0, bound, ef,
        funs.are_of.rt_lt.def(rest, s, k, 1n+u0, bound, base, hr, hbase))

def rt.are_of(+y: Rt.Layout) -> {Nt.Fun.are_of(Rt.Runtime.funs.of(y), Nt.Home.rt{}, 0n) == True{} : Bool}:
  {==}

def rt.len(+y: Rt.Layout) -> {List.length(&2, Nt.Fun, Rt.Runtime.funs.of(y)) == 127n : Nat}:
  {==}

def start.are_of.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  K.P2({Nt.Fun.are_of(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nt.Home.rt{}, 127n) == True{} : Bool},
       {List.length(&2, Nt.Fun, Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}}))) == 2n : Nat}):
  match g:
    case Some{Nv.Sig.fun{_}}:
      ({==}, {==})
    case Some{Nv.Sig.run{}}:
      ({==}, {==})
    case None{}:
      ({==}, {==})

def start.are_of(+ds: List<&2, Bk.Def>) ->
  K.P2({Nt.Fun.are_of(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Nt.Home.rt{}, 127n) == True{} : Bool},
       {List.length(&2, Nt.Fun, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds)))) == 2n : Nat}):
  start.are_of.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)),
    Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], Bd.Known.ifaces(Bd.Known.of(0n, ds)))))

def base.distinct.of(+rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>,
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_len: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, 127n) == True{} : Bool},
  +hs_len: {List.length(&2, Nt.Fun, sf) == 2n : Nat}) ->
  K.P2(Nu.DistinctKeys(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
    K.P2(AllValid(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
      RtLt(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), 129n))):
  +s_bs = Ls.Funs.bodies(sf, Nil{})
  +hs_le : Le(Nat.add(127n, List.length(&2, Nt.Fun, sf)), 129n) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, sf), 2n, hs_len) : Le(Nat.add(127n, _), 129n); {==})
  +hs_d = funs.are_of.distinct.home(sf, Nt.Home.rt{}, 127n, 129n, Nil{}, hs_of, {==}, hs_le, Unit{}, Unit{}, Unit{})
  +hs_dk = K.p2.fst(Nu.DistinctKeys(s_bs), AllValid(s_bs), hs_d)
  +hs_v = K.p2.snd(Nu.DistinctKeys(s_bs), AllValid(s_bs), hs_d)
  +hs_rt = funs.are_of.rt_lt.rt(sf, 127n, 129n, Nil{}, hs_of, hs_le, Unit{})
  +hs_ge = funs.are_of.rt_ge.rt(sf, 127n, 127n, Nil{}, hs_of, {==}, Unit{})
  +hr_le127 : Le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), 127n) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_len) : Le(_, 127n); {==})
  +hr_le129 : Le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), 129n) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_len) : Le(_, 129n); {==})
  +hr_d = funs.are_of.distinct.rt_ge(rs, 0n, 127n, s_bs, hr_of, {==}, hr_le127, hs_dk, hs_v, hs_ge)
  +hr_dk = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(rs, s_bs)), AllValid(Ls.Funs.bodies(rs, s_bs)), hr_d)
  +hr_v = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(rs, s_bs)), AllValid(Ls.Funs.bodies(rs, s_bs)), hr_d)
  +hr_rt = funs.are_of.rt_lt.rt(rs, 0n, 129n, s_bs, hr_of, hr_le129, hs_rt)
  (hr_dk, (hr_v, hr_rt))

def base.home_absent.of(+rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>,
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, 127n) == True{} : Bool}) ->
  HomeAbsent(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), Nt.Home.def{s, k}):
  funs.are_of.home_absent(rs, Nt.Home.rt{}, 0n, Nt.Home.def{s, k}, Ls.Funs.bodies(sf, Nil{}), hr_of, {==},
    funs.are_of.home_absent(sf, Nt.Home.rt{}, 127n, Nt.Home.def{s, k}, Nil{}, hs_of, {==}, Unit{}))

def parts.home_absent.step(m: Maybe<Bk.Term>, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +h2: Nt.Home,
  +eg: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  +hne: {Nt.Home.is_eq(Nt.Home.def{s, k}, h2) == False{} : Bool},
  hrest: HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), h2)) ->
  HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), h2):
  match m eg:
    case None{} eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), h2)
      hrest
    case Some{+v} eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(Bd.Known.of(0n, all), s, d0)
      +eb = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(z), bs_def, bs, eb),
          Pe.side(s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +hof : {Nt.Fun.are_of(fs, Nt.Home.def{s, k}, 0n) == True{} : Bool} =
        (%Equal.sym(List<&2, Nt.Fun>, fs, Sl.Blocks.each(bs), ef) : {Nt.Fun.are_of(_, Nt.Home.def{s, k}, 0n) == True{} : Bool};
         blocks.each.are_of(bs, Nt.Home.def{s, k}, 0n, Who.names(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), d0)))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), h2)
      funs.are_of.home_absent(fs, Nt.Home.def{s, k}, 0n, h2,
        Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), hof, hne, hrest)

def parts.home_absent(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +h2: Nt.Home,
  +hn: {Bp.Homes.has(hs, h2) == False{} : Bool},
  hbase: HomeAbsent(base, h2)) ->
  HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), h2):
  match hs hn:
    case Nil{} _:
      hbase
    case Con{Nt.Home.rt{}, +rest} h0:
      parts.home_absent(all, rest, base, h2, We.or.false.r(Nt.Home.is_eq(Nt.Home.rt{}, h2), Bp.Homes.has(rest, h2), h0), hbase)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hne = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{s, k}, h2), Bp.Homes.has(rest, h2), h0)
      +hr = We.or.false.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h2), Bp.Homes.has(rest, h2), h0)
      parts.home_absent.step(Gh.bod(El.Book.get(all, k)), all, s, k, rest, base, h2, Cf.get(all, k), hne,
        parts.home_absent(all, rest, base, h2, hr, hbase))

def parts.distinct.step(m: Maybe<Bk.Term>, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +lim: Nat,
  +em: {Gh.bod(El.Book.get(all, k)) == m : Maybe<Bk.Term>},
  +eg: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  +hsz: Le(Nat.add(19n, Pg.Form.size.defs(all)), lim),
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool},
  +hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  +hrest: K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), 129n))),
  hbase_abs: HomeAbsent(base, Nt.Home.def{s, k})) ->
  K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(0n, all))), base), 129n))):
  match m em eg:
    case None{} _ eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)),
          K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)),
            RtLt(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), 129n)))
      hrest
    case Some{+v} em0 eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(Bd.Known.of(0n, all), s, d0)
      +eb = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(z), bs_def, bs, eb),
          Pe.side(s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +hof : {Nt.Fun.are_of(fs, Nt.Home.def{s, k}, 0n) == True{} : Bool} =
        (%Equal.sym(List<&2, Nt.Fun>, fs, Sl.Blocks.each(bs), ef) : {Nt.Fun.are_of(_, Nt.Home.def{s, k}, 0n) == True{} : Bool};
         blocks.each.are_of(bs, Nt.Home.def{s, k}, 0n, Who.names(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), d0)))
      +elen : {List.length(&2, Nt.Fun, fs) == List.length(&2, Fl.Block, bs) : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Fun, fs), List.length(&2, Nt.Fun, Sl.Blocks.each(bs)), List.length(&2, Fl.Block, bs),
          Equal.cong(List<&2, Nt.Fun>, Nat, xs => List.length(&2, Nt.Fun, xs), fs, Sl.Blocks.each(bs), ef),
          blocks.each.len.eq(bs))
      +hlen_lim : Le(List.length(&2, Nt.Fun, fs), lim) =
        (%Equal.sym(Nat, List.length(&2, Nt.Fun, fs), List.length(&2, Fl.Block, bs), elen) : Le(_, lim);
         Li.le([List.length(&2, Fl.Block, bs), Pg.Form.size.term(v), List.length(&2, Word(8n), k), Pg.Form.size.defs(all), lim], [Li.F{Li.V{0n}, Li.P{Li.C{19n}, Li.V{1n}}},
            Li.F{Li.P{Li.C{15n}, Li.P{Li.P{Li.M{72n, Li.V{2n}}, Li.P{Li.C{3n}, Li.V{1n}}}, Li.C{3n}}}, Li.V{3n}},
            Li.F{Li.P{Li.C{19n}, Li.V{3n}}, Li.V{4n}}], Li.V{0n}, Li.V{4n}, (def.blocks.len.le(all, s, k, v), (book.get.size(all, k, v, em0), (hsz, {==})))))
      +rest_bs = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all))), base)
      +hdk_r = K.p2.fst(Nu.DistinctKeys(rest_bs), K.P2(AllValid(rest_bs), RtLt(rest_bs, 129n)), hrest)
      +hr2 = K.p2.snd(Nu.DistinctKeys(rest_bs), K.P2(AllValid(rest_bs), RtLt(rest_bs, 129n)), hrest)
      +hv_r = K.p2.fst(AllValid(rest_bs), RtLt(rest_bs, 129n), hr2)
      +hrt_r = K.p2.snd(AllValid(rest_bs), RtLt(rest_bs, 129n), hr2)
      +hha = parts.home_absent(all, rest, base, Nt.Home.def{s, k}, hn, hbase_abs)
      +hd = funs.are_of.distinct.home(fs, Nt.Home.def{s, k}, 0n, lim, rest_bs, hof, hfit_lim, hlen_lim, hdk_r, hv_r, hha)
      +hdk = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(fs, rest_bs)), AllValid(Ls.Funs.bodies(fs, rest_bs)), hd)
      +hv = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(fs, rest_bs)), AllValid(Ls.Funs.bodies(fs, rest_bs)), hd)
      +hrt = funs.are_of.rt_lt.def(fs, s, k, 0n, 129n, rest_bs, hof, hrt_r)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)),
          K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base)),
            RtLt(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, Bd.Known.of(0n, all), Bp.Homes.parts(rest, Bd.Defs.of(all), Bd.Known.of(0n, all)))), base), 129n)))
      (hdk, (hv, hrt))

def parts.distinct(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>, +lim: Nat,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +hsz: Le(Nat.add(19n, Pg.Form.size.defs(all)), lim),
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, 127n) == True{} : Bool},
  hbase: K.P2(Nu.DistinctKeys(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
    K.P2(AllValid(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
      RtLt(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), 129n)))) ->
  K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})))),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})))),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(all), Bd.Known.of(0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))), 129n))):
  match hs once:
    case Nil{} _:
      hbase
    case Con{Nt.Home.rt{}, +rest} h0:
      parts.distinct(all, rest, rs, sf, lim, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0), hsz, hfit_lim, hr_of, hs_of, hbase)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = We.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      parts.distinct.step(Gh.bod(El.Book.get(all, k)), all, s, k, rest, Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), lim, {==}, Cf.get(all, k), hsz, hfit_lim, hn,
        parts.distinct(all, rest, rs, sf, lim, hr, hsz, hfit_lim, hr_of, hs_of, hbase),
        base.home_absent.of(rs, sf, s, k, hr_of, hs_of))

def dk.boot_turn(b_boot: Cd.Body, b_turn: Cd.Body, +pb: List<&2, Cd.Body>,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn},
  et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
  hka_boot: Nu.KeyAbsent(pb, Lk.Fn.key(Lk.Fn.boot())),
  hka_turn: Nu.KeyAbsent(pb, Lk.Fn.key(Lk.Fn.turn())),
  hp_dk: Nu.DistinctKeys(pb)) -> Nu.DistinctKeys(Con{b_boot, Con{b_turn, pb}}):
  match b_boot b_turn eb et:
    case Cd.Body{+fb, _, _, _} Cd.Body{+ft, _, _, _} +eb0 +et0:
      (((%Equal.sym(Nt.Fn, fb, Lk.Fn.boot(), eb0) : {Sd.Name.is_eq(Lk.Fn.key(_), Lk.Fn.key(ft)) == False{} : Bool};
         %Equal.sym(Nt.Fn, ft, Lk.Fn.turn(), et0) : {Sd.Name.is_eq(Lk.Fn.key(Lk.Fn.boot()), Lk.Fn.key(_)) == False{} : Bool}; {==}),
        (%Equal.sym(Nt.Fn, fb, Lk.Fn.boot(), eb0) : Nu.KeyAbsent(pb, Lk.Fn.key(_)); hka_boot)),
       ((%Equal.sym(Nt.Fn, ft, Lk.Fn.turn(), et0) : Nu.KeyAbsent(pb, Lk.Fn.key(_)); hka_turn), hp_dk))

def all.distinct.of(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +lim: Nat,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn},
  et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_len: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +hsz: Le(Nat.add(19n, Pg.Form.size.defs(ds)), lim),
  +hfit_lim: {N.fits(24n, lim) == True{} : Bool}) ->
  {Lk.Places.distinct(Con{b_boot, Con{b_turn, Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}}, Nm.Trie.empty{}) == True{} : Bool}:
  +sf = Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds)))
  +hs_both = start.are_of(ds)
  +hs_of = K.p2.fst({Nt.Fun.are_of(sf, Nt.Home.rt{}, 127n) == True{} : Bool}, {List.length(&2, Nt.Fun, sf) == 2n : Nat}, hs_both)
  +hs_len = K.p2.snd({Nt.Fun.are_of(sf, Nt.Home.rt{}, 127n) == True{} : Bool}, {List.length(&2, Nt.Fun, sf) == 2n : Nat}, hs_both)
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))
  +pb = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds))), base)
  +hp = parts.distinct(ds, hs, rs, sf, lim, once, hsz, hfit_lim, hr_of, hs_of, base.distinct.of(rs, sf, hr_of, hr_len, hs_of, hs_len))
  +hp_dk = K.p2.fst(Nu.DistinctKeys(pb), K.P2(AllValid(pb), RtLt(pb, 129n)), hp)
  +hp_r = K.p2.snd(Nu.DistinctKeys(pb), K.P2(AllValid(pb), RtLt(pb, 129n)), hp)
  +hp_v = K.p2.fst(AllValid(pb), RtLt(pb, 129n), hp_r)
  +hp_rt = K.p2.snd(AllValid(pb), RtLt(pb, 129n), hp_r)
  Po.keys.to.places.distinct(Con{b_boot, Con{b_turn, pb}},
    dk.boot_turn(b_boot, b_turn, pb, eb, et,
      key_absent.of.rt_lt(pb, 4000n, 129n, {==}, {==}, hp_v, hp_rt),
      key_absent.of.rt_lt(pb, 4001n, 129n, {==}, {==}, hp_v, hp_rt), hp_dk))

def size.plus19.le(+s: Nat, +a: U32, +b: U32, +c: U32,
  hs: Le(s, U32.to_nat(b)),
  ea: {U32.to_nat(a) == 19n : Nat},
  eadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}) -> Le(Nat.add(19n, s), U32.to_nat(c)):
  +e19 : {Nat.add(19n, U32.to_nat(b)) == U32.to_nat(c) : Nat} =
    (%ea : {Nat.add(_, U32.to_nat(b)) == U32.to_nat(c) : Nat}; eadd)
  %e19 : Le(Nat.add(19n, s), _)
  Li.le([s, U32.to_nat(b)], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.C{19n}, Li.V{0n}}, Li.P{Li.C{19n}, Li.V{1n}}, (hs, {==}))

def source.distinct(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +few: Le(Pg.Form.size.defs(ds), U32.to_nat(4186111)),
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  {Lk.Places.distinct(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}}, Nm.Trie.empty{}) == True{} : Bool}:
  all.distinct.of(
    Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    Rt.Runtime.funs.of(y), ds, hs, U32.to_nat(4186130),
    out.body.fn(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    rt.are_of(y), rt.len(y), once,
    size.plus19.le(Pg.Form.size.defs(ds), 19, 4186111, 4186130, few, {==}, Plb.add.lit(19, 4186111, 4186130, {==}, {==})),
    Po.lt24.fits(4186130, {==}))

# Section 6b: Bodies.lack == False for plain-code programs
# --------------------------------------------------------

# Part 6b.1: Places membership (FnIn) and RtFn checks for Boot, Turn, Runtime
# ---------------------------------------------------------------------------

# Part 6b.2: Spirv/Code preservation (FunOk -> Words.lack == False)
# -----------------------------------------------------------------

# Part 6b.3: Select preservation (FlCodeOk -> FunOk)
# --------------------------------------------------

# Part 6b.4: Plain Naive + Flat reference invariants (FnRefOk & Def.run no-pap)
# -----------------------------------------------------------------------------

# Naive code reference invariant (Cd0RefOk)
# -----------------------------------------

# Flat preservation of reference invariants (code.flat.ref_ok)
# ------------------------------------------------------------

# Part 6b.4b: Def.run no-pap (run.term.ref_ok), def.blocks.ref_ok, and source.lack
# --------------------------------------------------------------------------------

# Who.Code.with commutation helpers
# ---------------------------------

# BadSym and Pend.two stuck theorem (term.two_bad.ref_ok)
# ------------------------------------------------------

# CountTrue, MaskBound, BadList, Ops symbolic execution
# -----------------------------------------------------

# Run-def invariant (AllVars, HeadInv, PendBad, run.term.ref_ok)
# --------------------------------------------------------------

# Flat.u == u_base + len(Flat.bs) and def.blocks.ref_ok
# -----------------------------------------------------

# Part 6b.4b.2: From FlCodeRefOk + Prog.is_closed to source.lack
# --------------------------------------------------------------

# Section 7: Final assembly and Spb.program.plain
# -----------------------------------------------

def le.of(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> Le(a, b):
  h

def le.to(+a: Nat, +b: Nat, h: Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

def plain.code.with_pages(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hlab: @+p: U32 -> {Lk.Labels.fit(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Lk.Labels.new())) == True{} : Bool},
  hdis: @+p: U32 -> {Lk.Places.distinct(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Nm.Trie.empty{}) == True{} : Bool},
  hlen: @+p: U32 -> {Nat.is_le(Nat.add(St.Bodies.len(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}), 5n), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +p = Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))
  St.program.code.gen(regs, bs, most, lim, htop, hlab(p), hdis(p), hlen(p))

def plain.code.nums(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +most: U32, +lim: U32,
  +b0: U32, +c_top: U32, +a_top: U32, +d_top: U32, +e_top: U32, +cap0: U32,
  +c_len: U32, +a_len: U32, +d_len: U32,
  +a_lab: U32, +b_lab: U32, +c_lab: U32, +d_lab: U32, +lim_lab: U32,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +closed: {Bp.Prog.is_closed(Bp.Book.prog(0n, ds, hs), Bd.Defs.of(ds)) == True{} : Bool},
  +few_le: Le(Pg.Form.size.defs(ds), U32.to_nat(b0)),
  +eb0: {b0 == 4186111 : U32},
  +ea_top: {U32.to_nat(a_top) == 5256n : Nat},
  +hmul_top1: {Nat.mul(64n, U32.to_nat(b0)) == U32.to_nat(c_top) : Nat},
  +hadd_top: {Nat.add(U32.to_nat(c_top), U32.to_nat(a_top)) == U32.to_nat(d_top) : Nat},
  +ecap: {Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215) == cap0 : U32},
  +hmul_top2: {Nat.mul(16n, U32.to_nat(cap0)) == U32.to_nat(e_top) : Nat},
  +hle_top: {U32.is_le(d_top, e_top) == True{} : Bool},
  +ea_len: {U32.to_nat(a_len) == 60000n : Nat},
  +hmul_len: {Nat.mul(256n, U32.to_nat(b0)) == U32.to_nat(c_len) : Nat},
  +hadd_len: {Nat.add(U32.to_nat(a_len), U32.to_nat(c_len)) == U32.to_nat(d_len) : Nat},
  +hle_len: {U32.is_le(d_len, lim) == True{} : Bool},
  +hle_66: {U32.is_le(b0, b_lab) == True{} : Bool},
  +ea_lab: {U32.to_nat(a_lab) == 8264n : Nat},
  +hadd_lab: {Nat.add(U32.to_nat(a_lab), U32.to_nat(b_lab)) == U32.to_nat(c_lab) : Nat},
  +hlt_lab: {U32.is_lt(c_lab, d_lab) == True{} : Bool},
  +hmul_lab: {Nat.mul(4n, U32.to_nat(lim_lab)) == U32.to_nat(d_lab) : Nat},
  +elim_lab: {lim_lab == 16777216 : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(St.Regs8(r0, r1, r2, r3, r4, r5, r6),
    Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}),
    most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +regs = St.Regs8(r0, r1, r2, r3, r4, r5, r6)
  +bs_src = Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})
  +hb0 = source.len.top(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, 0, once)
  +htop_src = K.p2.snd(Le(Nat.add(St.Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(regs, 0), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs_src}}), 5n), Nat.add(60000n, Nat.mul(256n, Pg.Form.size.defs(ds)))),
    Le(Nat.mul(16n, Lk.Bodies.top(bs_src, 8n)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)), hb0)
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  +hmul2 : {Nat.mul(16n, U32.to_nat(cap)) == U32.to_nat(e_top) : Nat} =
    (%Equal.sym(U32, cap, cap0, ecap) : {Nat.mul(16n, U32.to_nat(_)) == U32.to_nat(e_top) : Nat}; hmul_top2)
  +htop : {Nat.is_le(Lk.Bodies.top(bs_src, 8n), U32.to_nat(cap)) == True{} : Bool} =
    le.to(Lk.Bodies.top(bs_src, 8n), U32.to_nat(cap),
      top.fit.of(Pg.Form.size.defs(ds), Lk.Bodies.top(bs_src, 8n), b0, c_top, a_top, d_top, e_top, cap,
        few_le, htop_src, ea_top, hmul_top1, hadd_top, hmul2, hle_top))
  +few_lab : {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b_lab)) == True{} : Bool} =
    K.le.trans(Pg.Form.size.defs(ds), U32.to_nat(b0), U32.to_nat(b_lab), le.to(Pg.Form.size.defs(ds), U32.to_nat(b0), few_le), Q.le.nat(b0, b_lab, hle_66))
  +few_dis : Le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) =
    (%eb0 : Le(Pg.Form.size.defs(ds), U32.to_nat(_)); few_le)
  plain.code.with_pages(regs, bs_src, most, lim, htop,
    +p =>
      +all_p : List<&2, Cd.Body> = Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs_src}}
      %Equal.sym(Bool, Lk.Labels.fit(Lk.Labels.of(all_p, Lk.Labels.new())), Plb.Labels.fit.at(Lk.Labels.of(all_p, Lk.Labels.new()), 16777216), Plb.labels.fit.eq(Lk.Labels.of(all_p, Lk.Labels.new()))) :
        {_ == True{} : Bool}
      %elim_lab : {Plb.Labels.fit.at(Lk.Labels.of(all_p, Lk.Labels.new()), _) == True{} : Bool}
      Plb.source.labs.at(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, a_lab, b_lab, c_lab, d_lab, lim_lab, once, few_lab, ea_lab, hadd_lab, hlt_lab, hmul_lab),
    +p => source.distinct(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, few_dis, once),
    +p =>
      +all_p : List<&2, Cd.Body> = Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs_src}}
      +hlen_src = K.p2.fst(Le(Nat.add(St.Bodies.len(all_p), 5n), Nat.add(60000n, Nat.mul(256n, Pg.Form.size.defs(ds)))),
        Le(Nat.mul(16n, Lk.Bodies.top(bs_src, 8n)), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 5256n)),
        source.len.top(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, once))
      le.to(Nat.add(St.Bodies.len(all_p), 5n), U32.to_nat(lim),
        len.fit.of(Pg.Form.size.defs(ds), Nat.add(St.Bodies.len(all_p), 5n), b0, c_len, a_len, d_len, lim,
          few_le, hlen_src, ea_len, hmul_len, hadd_len, hle_len)))

def mul.double.l(a: Nat, +b: Nat) -> {Nat.mul(Nat.double(a), b) == Nat.double(Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      +x = Nat.mul(p, b)
      %Equal.sym(Nat, Nat.mul(Nat.double(p), b), Nat.double(x), mul.double.l(p, b)) :
        {Nat.add(b, Nat.add(b, _)) == Nat.double(Nat.add(b, x)) : Nat}
      Equal.trans(Nat, Nat.add(b, Nat.add(b, Nat.double(x))), Nat.add(Nat.add(b, b), Nat.double(x)), Nat.double(Nat.add(b, x)),
        Equal.sym(Nat, Nat.add(Nat.add(b, b), Nat.double(x)), Nat.add(b, Nat.add(b, Nat.double(x))), K.add.assoc(b, b, Nat.double(x))),
        (%Gn.double.add(b) : {Nat.add(_, Nat.double(x)) == Nat.double(Nat.add(b, x)) : Nat}; Gn.add.double(b, x)))

def mul.twice.l(k: Nat, +m: Nat, +b: Nat) -> {Nat.mul(Gn.Nat.twice(k, m), b) == Gn.Nat.twice(k, Nat.mul(m, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %mul.double.l(m, b) : {Nat.mul(Gn.Nat.twice(p, Nat.double(m)), b) == Gn.Nat.twice(p, _) : Nat}
      mul.twice.l(p, Nat.double(m), b)

def mul.pow2.lit(+k: Nat, +m: Nat, +a: U32, +b: U32,
  em: {Gn.Nat.twice(k, 1n) == m : Nat},
  hf: {Gn.Twice.fits(k, a) == True{} : Bool},
  he: {Gn.Twice(k, a) == b : U32}) ->
  {Nat.mul(m, U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  +x = U32.to_nat(a)
  %em : {Nat.mul(_, x) == U32.to_nat(b) : Nat}
  %he : {Nat.mul(Gn.Nat.twice(k, 1n), x) == U32.to_nat(_) : Nat}
  Equal.trans(Nat, Nat.mul(Gn.Nat.twice(k, 1n), x), Gn.Nat.twice(k, x), U32.to_nat(Gn.Twice(k, a)),
    (%K.add.zero(x) : {Nat.mul(Gn.Nat.twice(k, 1n), x) == Gn.Nat.twice(k, _) : Nat}; mul.twice.l(k, 1n, x)),
    Equal.sym(Nat, U32.to_nat(Gn.Twice(k, a)), Gn.Nat.twice(k, x), Gn.lit.twice(k, a, hf)))

def plain.code.go(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +most: U32, +lim: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32},
  +elim: {lim == Lk.Code.limit() : U32},
  wf: Wp.WalkFrom(Rt.Runtime.funs.of(y), 0n, ds)) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(St.Regs8(r0, r1, r2, r3, r4, r5, r6),
    Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  (+hs, (+ok, +eb)) = wf
  +once = K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(0n, ds, hs), Bd.Defs.of(ds)), ok)
  +closed = K.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(0n, ds, hs), Bd.Defs.of(ds)), ok)
  +regs = St.Regs8(r0, r1, r2, r3, r4, r5, r6)
  +bs_src = Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})
  +ecap : {Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215) == 16777215 : U32} =
    (%Equal.sym(U32, most, Sb.Locals.most(), emost) : {Bool.pick(U32, U32.is_lt(_, 16777216), _, 16777215) == 16777215 : U32}; {==})
  +hle_lim : {U32.is_le(1071704416, lim) == True{} : Bool} =
    (%Equal.sym(U32, lim, Lk.Code.limit(), elim) : {U32.is_le(1071704416, _) == True{} : Bool}; {==})
  %Equal.sym(List<&2, Cd.Body>, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), bs_src, eb) :
    Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, _, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>
  plain.code.nums(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, most, lim,
    4186111, 267911104, 5256, 267916360, 268435440, 16777215,
    1071644416, 60000, 1071704416,
    8264, 66977791, 66986055, 67108864, 16777216,
    once, closed, le.of(Pg.Form.size.defs(ds), U32.to_nat(4186111), few), {==},
    {==}, mul.pow2.lit(6n, 64n, 4186111, 267911104, {==}, {==}, {==}), Plb.add.lit(267911104, 5256, 267916360, {==}, {==}),
    ecap, mul.pow2.lit(4n, 16n, 16777215, 268435440, {==}, {==}, {==}), {==},
    {==}, mul.pow2.lit(8n, 256n, 4186111, 1071644416, {==}, {==}, {==}), Plb.add.lit(60000, 1071644416, 1071704416, {==}, {==}), hle_lim,
    {==}, {==}, Plb.add.lit(8264, 66977791, 66986055, {==}, {==}), {==}, mul.pow2.lit(2n, 4n, 16777216, 67108864, {==}, {==}, {==}), {==})

def plain.code.step(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd,
  +most: U32, +lim: U32, +y: Rt.Layout, +ds: List<&2, Bk.Def>,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32},
  +elim: {lim == Lk.Code.limit() : U32},
  h0: {St.Wd.is_adr(w0) == True{} : Bool}, h1: {St.Wd.is_adr(w1) == True{} : Bool}, h2: {St.Wd.is_adr(w2) == True{} : Bool},
  h3: {St.Wd.is_adr(w3) == True{} : Bool}, h4: {St.Wd.is_adr(w4) == True{} : Bool}, h5: {St.Wd.is_adr(w5) == True{} : Bool},
  h6: {St.Wd.is_adr(w6) == True{} : Bool}, h7: {St.Wd.is_nil(w7) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7],
    Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  Goal = Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7],
    Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>
  St.with.adr(w0, h0, Goal, +r0 => e0 =>
    St.with.adr(w1, h1, Goal, +r1 => e1 =>
      St.with.adr(w2, h2, Goal, +r2 => e2 =>
        St.with.adr(w3, h3, Goal, +r3 => e3 =>
          St.with.adr(w4, h4, Goal, +r4 => e4 =>
            St.with.adr(w5, h5, Goal, +r5 => e5 =>
              St.with.adr(w6, h6, Goal, +r6 => e6 =>
                (%Equal.sym(List<&2, Nt.Wd>, [w0, w1, w2, w3, w4, w5, w6, w7], St.Regs8(r0, r1, r2, r3, r4, r5, r6),
                  St.con.eq(Nt.Wd, w0, Nt.Wd.adr{r0}, [w1, w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e0,
                    St.con.eq(Nt.Wd, w1, Nt.Wd.adr{r1}, [w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e1,
                      St.con.eq(Nt.Wd, w2, Nt.Wd.adr{r2}, [w3, w4, w5, w6, w7], [Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e2,
                        St.con.eq(Nt.Wd, w3, Nt.Wd.adr{r3}, [w4, w5, w6, w7], [Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e3,
                          St.con.eq(Nt.Wd, w4, Nt.Wd.adr{r4}, [w5, w6, w7], [Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e4,
                            St.con.eq(Nt.Wd, w5, Nt.Wd.adr{r5}, [w6, w7], [Nt.Wd.adr{r6}, Nt.Wd.nil{}], e5,
                              St.con.eq(Nt.Wd, w6, Nt.Wd.adr{r6}, [w7], [Nt.Wd.nil{}], e6,
                                St.con.eq(Nt.Wd, w7, Nt.Wd.nil{}, Nil{}, Nil{}, St.wd.nil.of(w7, h7), {==}))))))))) :
                  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(_, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
                plain.code.go(r0, r1, r2, r3, r4, r5, r6, y, ds, most, lim, few, emost, elim, Wp.walk.from(Rt.Runtime.funs.of(y), 0n, ds))))))))))

def plain.code.regs(xs: List<&2, Nt.Wd>, +most: U32, +lim: U32, +y: Rt.Layout, +ds: List<&2, Bk.Def>,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +h: {St.Regs.ok(xs) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32},
  +elim: {lim == Lk.Code.limit() : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  match xs h:
    case Nil{} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Nil{}, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Nil{}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Nil{}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Con{w2, Nil{}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6], Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}} +h0:
      +p1 = K.and.r(St.Wd.is_adr(w0), Bool.and(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))))), h0)
      +p2 = K.and.r(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))))), p1)
      +p3 = K.and.r(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))), p2)
      +p4 = K.and.r(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))), p3)
      +p5 = K.and.r(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))), p4)
      +p6 = K.and.r(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)), p5)
      plain.code.step(w0, w1, w2, w3, w4, w5, w6, w7, most, lim, y, ds, few, emost, elim,
        K.and.l(St.Wd.is_adr(w0), Bool.and(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))))), h0),
        K.and.l(St.Wd.is_adr(w1), Bool.and(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))))), p1),
        K.and.l(St.Wd.is_adr(w2), Bool.and(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))))), p2),
        K.and.l(St.Wd.is_adr(w3), Bool.and(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)))), p3),
        K.and.l(St.Wd.is_adr(w4), Bool.and(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7))), p4),
        K.and.l(St.Wd.is_adr(w5), Bool.and(St.Wd.is_adr(w6), St.Wd.is_nil(w7)), p5),
        K.and.l(St.Wd.is_adr(w6), St.Wd.is_nil(w7), p6),
        K.and.r(St.Wd.is_adr(w6), St.Wd.is_nil(w7), p6))
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}} h0:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h0)

def plain.code.box(+b: Lk.Box, +y: Rt.Layout, +ds: List<&2, Bk.Def>, +most: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds))
  %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, bs, most), Lk.Program.code.with(Lk.Box.regs(b), bs, most, Lk.Box.limit(b)), St.program.code.box.def(b, bs, most)) :
    Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>
  plain.code.regs(Lk.Box.regs(b), most, Lk.Box.limit(b), y, ds, few, St.box.regs.ok(b), emost, St.box.lim.eq(b))

def plain.bytes.from(+b: Lk.Box, +rt: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +most: U32,
  h: Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{ws} : Maybe<&2, List<&2, U32>>}>) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  (+ws, ew) = h
  (Sb.Code.bytes.box(b, ws),
   (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most), Some{ws}, ew) :
     {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, xs => Sb.Code.bytes.box(b, xs), _) == Some{Sb.Code.bytes.box(b, ws)} : Maybe<&2, List<&2, Word(8n)>>}; {==}))

def plain.bytes.at(+b: Lk.Box, +y: Rt.Layout, +ds: List<&2, Bk.Def>, +most: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32}) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  plain.bytes.from(b, Rt.Runtime.funs.of(y), ds, most, plain.code.box(b, y, ds, most, few, emost))

def plain.bytes.subst(+b: Lk.Box, +rt1: List<&2, Nt.Fun>, +rt2: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +most: U32,
  e: {rt1 == rt2 : List<&2, Nt.Fun>},
  h: Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt2, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt1, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  %Equal.sym(List<&2, Nt.Fun>, rt1, rt2, e) :
    Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>
  h

def eq.copy(-A: Data, +x: A, +y: A, e: {x == y : A}, -P: Type, cont: @+h: {x == y : A} -> P) -> P:
  fn : (@+h: {x == y : A} -> P) -> P =
    %Equal.sym(A, x, y, e) : (@+h: {_ == y : A} -> P) -> P
    g => g({==})
  fn(cont)

def plain.bytes.exists(-A: Data, -P: @-x: A -> Data, h: Sigma<&2, &2, A, x => P(x)>) -> Exists(A, P):
  (x, p) = h
  (x, p)

def plain.bytes.def(+ds: List<&2, Bk.Def>,
  h: Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>) ->
  Exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}):
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds))
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes(bs, Sb.Locals.most()), Sb.Bodies.bytes.of(Lk.Box{}, bs, Sb.Locals.most()), Wp.bodies.bytes.def(bs, Sb.Locals.most())) :
    Exists(List<&2, Word(8n)>, w => {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>})
  plain.bytes.exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(Lk.Box{}, bs, Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, h)

# LAW: a book has a SPIR-V program of its plain code when it has at most 4,186,111 nodes
def Spb.program.plain(ds, few):
  eq.copy(Bool, Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)), True{}, few,
    Exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}),
    +few_m =>
      plain.bytes.def(ds,
        plain.bytes.subst(Lk.Box{}, Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), ds, Sb.Locals.most(), Se.runtime.eq(),
          plain.bytes.at(Lk.Box{}, Rt.Layout.main(), ds, Sb.Locals.most(), few_m, {==}))))
