# SPIR-V Build: word-length, local-count, and Spb.program.plain
# ===================================================================
#
# Proves for any plain-code book ds with Pg.Form.size.defs(ds) <= U32.to_nat(4186111):
#   1. Total linked U32 word length <= 192 * Pg.Form.size.defs(ds) + C_base <= Lk.Code.limit().
#   2. Maximum locals used per function satisfies
#      16 * Bodies.top(bs, 8n) <= 64 * Pg.Form.size.defs(ds) + 5264 <= 16 * Sb.Locals.most().
#   3. Combined with plain_labs.bend, proves Spb.program.plain.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/sums.bend as Su
import ../../Link/proofs/test_steps.bend as Length
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Levels/proofs/all.bend as La
import ../../../../Compiler/Code/impl.bend as Cd0
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Naive/proofs/ghost.bend as Gh
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Native/proofs/view.bend as Vw
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ../../../../Compiler/Flat/proofs/slim.bend as Sm
import ../../../../Compiler/Flat/proofs/asks.bend as As
import ../../../../Compiler/Flat/proofs/run_levels.bend as L
import ../../../../Compiler/Flat/proofs/weight_place.bend as Pc
import ../../../../Compiler/Flat/proofs/weight_spec.bend as Ws
import ../../../../Compiler/Flat/proofs/weight_kit.bend as Kt
import ../../../../Compiler/Flat/proofs/weight_term.bend as Te
import ../../../../Compiler/Flat/proofs/few_names.bend as Fn
import ../../../../Compiler/Flat/proofs/few_select.bend as Fs2
import ../../../../Compiler/Flat/proofs/few_flat.bend as Ff
import ../../../../Compiler/Flat/proofs/few_code.bend as Fc2
import ../../../../Compiler/Flat/proofs/few_defs.bend as Fd
import ../../../../Compiler/Flat/proofs/few_naive.bend as Fr
import ../../../../Compiler/Flat/proofs/few_terms.bend as Ft
import ../../../../Compiler/Flat/proofs/few_sums.bend as Fm
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Who
import ../../../../Compiler/Flat/proofs/bytes_walk.bend as Bwk
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../../../Compiler/Drive/proofs/prog_land.bend as Land
import ../../../../Compiler/Drive/proofs/prog_part.bend as Part
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../../shared/label.bend as Lb
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/prog_ok.bend as Po
import ../impl.bend as Sb
import ../program.bend as Spb
import ./status.bend as St
import ../../../shared/proofs/walk_homes.bend as We
import ../../../shared/proofs/walk_ends.bend as Wn
import ./walk_prog.bend as Wp
import ./plain_labs.bend as Plb
import ./rt_len.bend as Rln
import ./rt_top_ok.bend as Rto
import ../../../../Shared/proofs/nums.bend as Nms

# Small arithmetic and max helpers
# --------------------------------

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def max.mono(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: Le(a1, a2), hb: Le(b1, b2)) -> Le(Nat.max(a1, b1), Nat.max(a2, b2)):
  As.max.le(a1, b1, Nat.max(a2, b2),
    K.le.trans(a1, a2, Nat.max(a2, b2), ha, As.max.l(a2, b2)),
    K.le.trans(b1, b2, Nat.max(a2, b2), hb, As.max.r(a2, b2)))

# Out combinator bounds (words + top, parametric over any tail r)
# ---------------------------------------------------------------

def ref.w.le(r: Cd.Ref) -> Le(Rln.Ref.w(r), 2n):
  match r:
    case Cd.Ref.const{+lo, +hi}:
      %Equal.sym(Nat, Rln.W32.m(1n, lo), 1n, Rln.w32.m.one(lo)) : Le(Nat.add(_, Rln.W32.m(1n, hi)), 2n)
      %Equal.sym(Nat, Rln.W32.m(1n, hi), 1n, Rln.w32.m.one(hi)) : Le(Nat.add(1n, _), 2n)
      {==}
    case Cd.Ref.local{_}: {==}
    case Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.reg{_}: {==}
    case Cd.Ref.any{}: {==}

def ref2.le(+x: Cd.Ref, +y: Cd.Ref, +k: Nat, +r: Nat, e: {k == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), r) : Nat}) -> Le(k, 8n+r):
  %Equal.sym(Nat, k, Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), r), e) : Le(_, 8n+r)
  Li.lin([Rln.Ref.w(x), Rln.Ref.w(y), r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{2n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}, {==}, (ref.w.le(x), (ref.w.le(y), {==})))

def ref1.le(+x: Cd.Ref, +k: Nat, +r: Nat, e: {k == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), 0n)), r) : Nat}) -> Le(k, 6n+r):
  %Equal.sym(Nat, k, Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), 0n)), r), e) : Le(_, 6n+r)
  Li.lin([Rln.Ref.w(x), r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, {==}, (ref.w.le(x), {==}))

def last.w.eq(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) ->
  {Rln.Out.w(Cd.Last(o, x, y, i, d, r)) == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r)) : Nat}:
  %Equal.sym(Nat, Rln.Out.w(Cd.Last(o, x, y, i, d, r)), Nat.add(Nat.add(3n, Nat.add(Rln.W32.m(1n, d), Nat.add(Rln.Ref.w(x), Rln.Ref.w(y)))), Rln.Out.w(r)), Rln.last.m(1n, o, x, y, i, d, r)) :
    {_ == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r)) : Nat}
  %Equal.sym(Nat, Rln.W32.m(1n, d), 1n, Rln.w32.m.one(d)) :
    {Nat.add(Nat.add(3n, Nat.add(_, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y)))), Rln.Out.w(r)) == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r)) : Nat}
  Rln.add31(1n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y)), Rln.Out.w(r))

def put.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Put(o, x, y, d, r)), 8n+Rln.Out.w(r)):
  ref2.le(x, y, Rln.Out.w(Cd.Put(o, x, y, d, r)), Rln.Out.w(r), Rln.put.m(1n, o, x, y, d, r))

def put.w.one(+o: Ma.Op, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), 6n+Rln.Out.w(r)):
  ref1.le(x, Rln.Out.w(Cd.Put(o, x, Cd.Ref.any{}, d, r)), Rln.Out.w(r), Rln.put.m(1n, o, x, Cd.Ref.any{}, d, r))

def give.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Give(o, x, y, d, r)), 8n+Rln.Out.w(r)):
  ref2.le(x, y, Rln.Out.w(Cd.Give(o, x, y, d, r)), Rln.Out.w(r), Rln.give.m(1n, o, x, y, d, r))

def give.w.one(+o: Ma.Op, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), 6n+Rln.Out.w(r)):
  ref1.le(x, Rln.Out.w(Cd.Give(o, x, Cd.Ref.any{}, d, r)), Rln.Out.w(r), Rln.give.m(1n, o, x, Cd.Ref.any{}, d, r))

def test.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Test(o, x, y, k, r)), 8n+Rln.Out.w(r)):
  ref2.le(x, y, Rln.Out.w(Cd.Test(o, x, y, k, r)), Rln.Out.w(r), Rln.test.m(1n, o, x, y, k, r))

def last.w.le(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Last(o, x, y, i, d, r)), 8n+Rln.Out.w(r)):
  ref2.le(x, y, Rln.Out.w(Cd.Last(o, x, y, i, d, r)), Rln.Out.w(r), last.w.eq(o, x, y, i, d, r))

def last.w.one(+o: Ma.Op, +x: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Last(o, x, Cd.Ref.any{}, i, d, r)), 6n+Rln.Out.w(r)):
  ref1.le(x, Rln.Out.w(Cd.Last(o, x, Cd.Ref.any{}, i, d, r)), Rln.Out.w(r), last.w.eq(o, x, Cd.Ref.any{}, i, d, r))

def steps.w.le(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Steps.put(ss, h, k, r)), Nat.add(Nat.mul(8n, List.length(&2, Cd.Step, ss)), Rln.Out.w(r))):
  match ss:
    case Nil{}:
      K.le.refl(Rln.Out.w(r))
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +o1 = Cd.Steps.put(rest, h, k, r)
      Li.lin([Rln.Out.w(Cd.Test(o, x, y, k, o1)), Rln.Out.w(o1), List.length(&2, Cd.Step, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==},
        (test.w.le(o, x, y, k, o1), (steps.w.le(rest, h, k, r), {==})))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +o1 = Cd.Steps.put(rest, h, k, r)
      Li.lin([Rln.Out.w(Cd.Test(Ma.Op.no{o}, x, y, h, o1)), Rln.Out.w(o1), List.length(&2, Cd.Step, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==},
        (test.w.le(Ma.Op.no{o}, x, y, h, o1), (steps.w.le(rest, h, k, r), {==})))

def test.steps.len(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Le(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), 2n):
  Length.test.steps.len_le2(o, x, y)

def test.steps.w.le(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), 16n+Rln.Out.w(r)):
  Li.lin([Rln.Out.w(Cd.Steps.put(Cd.Test.steps(o, x, y), h, k, r)), List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Hy{8n, Li.Ex.v{1n}, Li.Ex.k{2n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}, {==},
    (steps.w.le(Cd.Test.steps(o, x, y), h, k, r), (test.steps.len(o, x, y), {==})))

def calc.w.le(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Calc.put(c, d, r)), 16n+Rln.Out.w(r)):
  match c:
    case Cd.Calc{+o, +x, +y}:
      Li.lin([Rln.Out.w(Cd.Give(o, x, y, d, r)), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}, {==}, (give.w.le(o, x, y, d, r), {==}))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      Li.lin([Rln.Out.w(Cd.Give(o, x, y, d, o1)), Rln.Out.w(o1), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}, {==},
        (give.w.le(o, x, y, d, o1), (give.w.le(p, Cd.Ref.local{d}, z, d, r), {==})))

def field.w.non(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))), 36n+Rln.Out.w(r)):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +ca = Cd.Calc.put(Cd.Special.field(s, i, x), d, g)
  +ts = Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)
  Li.lin([Rln.Out.w(ts), Rln.Out.w(ca), Rln.Out.w(g), Rln.Out.w(cell), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n36()}, Li.Ex.v{4n}}, {==},
    (test.w.le(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca),
     (calc.w.le(Cd.Special.field(s, i, x), d, g),
      (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(cell), Rln.go.m(1n, Cd.Out.count(r), cell)),
       (give.w.le(Ma.Op.load{}, x, Cd.Num(i), d, r), {==})))))

def field.w.le(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Field.put(s, i, x, d, r)), 36n+Rln.Out.w(r)):
  match s:
    case Nt.Special.none{}:
      Li.lin([Rln.Out.w(Cd.Load.put(x, i, d, r)), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n36()}, Li.Ex.v{1n}}, {==}, (give.w.le(Ma.Op.load{}, x, Cd.Num(i), d, r), {==}))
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

# Simple Native expressions (every env entry in plain Select)
# -----------------------------------------------------------

def Simple(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.loc{_}:
      True{}
    case Nt.Exp.imm{_}:
      True{}
    case Nt.Exp.load{Nt.Exp.loc{_}, i}:
      Nat.is_lt(i, Nms.n1000())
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

def exp.loads.simple(n: Nat, +l: Nat, +i: Nat, +h: Le(Nat.add(n, i), Nms.n1000())) ->
  {ExpsSimple(Sl.Exp.loads(n, l, i)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hlt : {Nat.is_lt(i, Nms.n1000()) == True{} : Bool} =
        K.le.lt(i, Nms.n1000(), Li.lin([p, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.k{Nms.n1000()}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (h, {==})))
      +hnext : Le(Nat.add(p, 1n+i), Nms.n1000()) =
        (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Le(_, Nms.n1000()); h)
      K.and.i(Nat.is_lt(i, Nms.n1000()), ExpsSimple(Sl.Exp.loads(p, l, 1n+i)), hlt, exp.loads.simple(p, l, 1n+i, hnext))

# Simple Exp.put / Exp.need / Exp.next bounds
# -------------------------------------------

def simple.elim(-P: Nt.Exp -> Type, e: Nt.Exp, h: {Simple(e) == True{} : Bool},
  hloc: @+i: Nat -> P(Nt.Exp.loc{i}),
  himm: @+w: Nt.Wd -> P(Nt.Exp.imm{w}),
  hload: @+j: Nat -> @+i: Nat -> {Nat.is_lt(i, Nms.n1000()) == True{} : Bool} -> P(Nt.Exp.load{Nt.Exp.loc{j}, i})) -> P(e):
  match e h:
    case Nt.Exp.loc{+i} _: hloc(i)
    case Nt.Exp.imm{+w} _: himm(w)
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt: hload(j, i, hlt)
    case Nt.Exp.reg{i} hf: K.ff(P(Nt.Exp.reg{i}), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.imm{w}, i}), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.reg{j}, i}), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.load{x, k}, i}), hf)
    case Nt.Exp.load{Nt.Exp.field{k, x, j}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.field{k, x, j}, i}), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.byte{x, y}, i}), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.op{o, x, y}, i}), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf: K.ff(P(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}), hf)
    case Nt.Exp.field{k, x, i} hf: K.ff(P(Nt.Exp.field{k, x, i}), hf)
    case Nt.Exp.byte{x, y} hf: K.ff(P(Nt.Exp.byte{x, y}), hf)
    case Nt.Exp.op{o, x, y} hf: K.ff(P(Nt.Exp.op{o, x, y}), hf)
    case Nt.Exp.if{o, x, y, a, b} hf: K.ff(P(Nt.Exp.if{o, x, y, a, b}), hf)

def simple.put.w(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Exp.put(e, d, t, r)), 6n+Rln.Out.w(r)):
  simple.elim(x => Le(Rln.Out.w(Cd.Exp.put(x, d, t, r)), 6n+Rln.Out.w(r)), e, h,
    +i => give.w.one(Ma.Op.move{}, Cd.Ref.local{i}, d, r),
    +w => give.w.one(Ma.Op.move{}, Cd.Wd.ref(w), d, r),
    +j => +i => hlt =>
      (%Equal.sym(Bool, Nat.is_lt(i, Nms.n1000()), True{}, hlt) :
        Le(Rln.Out.w(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)),
          Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i), Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
          Bool.pick(Cd.Out, True{}, Cd.Load.put(Cd.Ref.local{j}, i, d, r), Cd.Exp.put(Nt.Exp.loc{j}, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), 6n+Rln.Out.w(r));
       give.w.one(Ma.Op.move{}, Cd.Ref.cell{j, i}, d, r)))

def simple.put.top(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exp.put(e, d, t, r)), Nat.max(1n+d, Rto.Out.top(r))):
  simple.elim(x => Le(Rto.Out.top(Cd.Exp.put(x, d, t, r)), Nat.max(1n+d, Rto.Out.top(r))), e, h,
    +i => Li.eq.le(Rto.Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)),
    +w => Li.eq.le(Rto.Out.top(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)),
    +j => +i => hlt =>
      (%Equal.sym(Bool, Nat.is_lt(i, Nms.n1000()), True{}, hlt) :
        Le(Rto.Out.top(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)),
          Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i), Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
          Bool.pick(Cd.Out, True{}, Cd.Load.put(Cd.Ref.local{j}, i, d, r), Cd.Exp.put(Nt.Exp.loc{j}, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), Nat.max(1n+d, Rto.Out.top(r)));
       Li.eq.le(Rto.Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Ref.cell{j, i}, Cd.Ref.any{}, d, r))))

def simple.place.true(e: Nt.Exp, h: {Simple(e) == True{} : Bool}) ->
  {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})) == True{} : Bool}:
  simple.elim(x => {Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})) == True{} : Bool}, e, h,
    +i => {==},
    +w => {==},
    +j => +i => hlt =>
      (%Equal.sym(Bool, Nat.is_lt(i, Nms.n1000()), True{}, hlt) : {Maybe.is_some(&2, Cd.Ref, Cd.Load.ref(_, Nt.Exp.loc{j}, i)) == True{} : Bool};
       {==}))

def simple.need.true(+e: Nt.Exp, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  {Cd.Exp.need(e, True{}, t, r) == r : Cd.Out}:
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, h)) :
    {Bool.pick(Cd.Out, _, r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}
  {==}

def simple.next.true(+e: Nt.Exp, +t: Nat, h: {Simple(e) == True{} : Bool}) -> {Cd.Exp.next(e, True{}, t) == t : Nat}:
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, h)) :
    {Bool.pick(Nat, _, t, 1n+t) == t : Nat}
  {==}

def pick.out.w(b: Bool, +a: Cd.Out, +c: Cd.Out, +k: Nat, ha: Le(Rln.Out.w(a), k), hc: Le(Rln.Out.w(c), k)) ->
  Le(Rln.Out.w(Bool.pick(Cd.Out, b, a, c)), k):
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
  Le(Rln.Out.w(Cd.Exp.need(e, ok, t, r)), 6n+Rln.Out.w(r)):
  pick.out.w(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), 6n+Rln.Out.w(r),
    Li.lin([Rln.Out.w(r)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}, {==}, {==}),
    simple.put.w(e, t, t, r, h))

def simple.need.top(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, h: {Simple(e) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exp.need(e, ok, t, r)), Nat.max(1n+t, Rto.Out.top(r))):
  Rto.pick.out.top(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), Nat.max(1n+t, Rto.Out.top(r)),
    As.max.r(1n+t, Rto.Out.top(r)), simple.put.top(e, t, t, r, h))

# Args, Jump, Call, Goto, Cell bounds for Simple expressions
# ----------------------------------------------------------

def args.one.w(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hx: {Simple(x) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Args.one(one, x, i, t, r)), 6n+Rln.Out.w(r)):
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)),
    Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    simple.need.true(x, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx)) : Le(Rln.Out.w(_), 6n+Rln.Out.w(r))
  put.w.one(one, Cd.Exp.ref(x, True{}, t), i, r)

def args.one.top(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hx: {Simple(x) == True{} : Bool}) ->
  {Rto.Out.top(Cd.Args.one(one, x, i, t, r)) == Rto.Out.top(r) : Nat}:
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)),
    Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    simple.need.true(x, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx)) : {Rto.Out.top(_) == Rto.Out.top(r) : Nat}
  Rto.put.top(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)

def args.two.w(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Args.two(two, x, y, i, t, r)), 14n+Rln.Out.w(r)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, q), q, simple.need.true(x, t, q, hx)) : Le(Rln.Out.w(_), 14n+Rln.Out.w(r))
  Li.lin([Rln.Out.w(q), Rln.Out.w(p), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{2n}}, {==},
    (simple.need.w(y, ok, u, p, hy), (put.w.le(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r), {==})))

def args.two.top(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Args.two(two, x, y, i, t, r)), Nat.max(1n+t, Rto.Out.top(r))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, t, q), q, simple.need.true(x, t, q, hx)) : Le(Rto.Out.top(_), Nat.max(1n+t, Rto.Out.top(r)))
  K.le.trans(Rto.Out.top(q), Nat.max(1n+u, Rto.Out.top(p)), Nat.max(1n+t, Rto.Out.top(r)),
    simple.need.top(y, ok, u, p, hy),
    (%Equal.sym(Nat, u, t, simple.next.true(x, t, hx)) : Le(Nat.max(1n+_, Rto.Out.top(p)), Nat.max(1n+t, Rto.Out.top(r)));
     %Equal.sym(Nat, Rto.Out.top(p), Rto.Out.top(r), Rto.put.top(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Rto.Out.top(r)));
     K.le.refl(Nat.max(1n+t, Rto.Out.top(r)))))

def jump.put.w(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Jump.put(es, f, i, t, r)), Nat.add(4n, Nat.add(Nat.mul(8n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r)))):
  match es:
    case Nil{}:
      Li.eq.le(Rln.Out.w(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), 4n+Rln.Out.w(r), last.w.eq(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r))
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      Li.lin([Rln.Out.w(Cd.Exp.need(x, False{}, t, l)), Rln.Out.w(l), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{2n}}, {==},
        (simple.need.w(x, False{}, t, l, hx), (last.w.one(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), i, f, r), {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      Li.lin([Rln.Out.w(Cd.Exp.need(x, False{}, t, q)), Rln.Out.w(q), Rln.Out.w(l), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{3n}}, {==},
        (simple.need.w(x, False{}, t, q, hx), (simple.need.w(y, False{}, u, l, hy), (last.w.le(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r), {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      Li.lin([Rln.Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Rln.Out.w(j), List.length(&2, Nt.Exp, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, {==},
        (args.two.w(Ma.Op.arg_two{}, x, y, i, t, j, hx, hy), (jump.put.w(Con{z, rest}, f, 2n+i, t, r, hr), {==})))

def jump.put.top(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Jump.put(es, f, i, t, r)), Nat.max(2n+t, Rto.Out.top(r))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Rto.Out.top(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), Rto.Out.top(r), Rto.last.top(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)) : Le(_, Nat.max(2n+t, Rto.Out.top(r)))
      As.max.r(2n+t, Rto.Out.top(r))
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      K.le.trans(Rto.Out.top(Cd.Exp.need(x, False{}, t, l)), Nat.max(1n+t, Rto.Out.top(l)), Nat.max(2n+t, Rto.Out.top(r)),
        simple.need.top(x, False{}, t, l, hx),
        (%Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)) : Le(Nat.max(1n+t, _), Nat.max(2n+t, Rto.Out.top(r)));
         max.mono(1n+t, 2n+t, Rto.Out.top(r), Rto.Out.top(r), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), K.le.refl(Rto.Out.top(r)))))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Rto.Out.top(q), Nat.max(2n+t, Rto.Out.top(r))) =
        K.le.trans(Rto.Out.top(q), Nat.max(1n+u, Rto.Out.top(l)), Nat.max(2n+t, Rto.Out.top(r)),
          simple.need.top(y, False{}, u, l, hy),
          (%Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)) : Le(Nat.max(1n+u, _), Nat.max(2n+t, Rto.Out.top(r)));
           max.mono(1n+u, 2n+t, Rto.Out.top(r), Rto.Out.top(r), exp.next.le(x, False{}, t), K.le.refl(Rto.Out.top(r)))))
      K.le.trans(Rto.Out.top(Cd.Exp.need(x, False{}, t, q)), Nat.max(1n+t, Rto.Out.top(q)), Nat.max(2n+t, Rto.Out.top(r)),
        simple.need.top(x, False{}, t, q, hx),
        As.max.le(1n+t, Rto.Out.top(q), Nat.max(2n+t, Rto.Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Rto.Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Rto.Out.top(r))), hq))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      K.le.trans(Rto.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Nat.max(1n+t, Rto.Out.top(j)), Nat.max(2n+t, Rto.Out.top(r)),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, j, hx, hy),
        As.max.le(1n+t, Rto.Out.top(j), Nat.max(2n+t, Rto.Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Rto.Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Rto.Out.top(r))),
          jump.put.top(Con{z, rest}, f, 2n+i, t, r, hr)))

def call.put.w(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Call.put(es, f, d, i, t, r)), Nat.add(8n, Nat.add(Nat.mul(7n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r)))):
  match es:
    case Nil{}:
      %Equal.sym(Nat, Rln.Out.w(Cd.Out.uses(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d)),
        Rln.Out.w(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)),
        Rln.out.uses.m(1n, Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d)) : Le(_, 8n+Rln.Out.w(r))
      last.w.le(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
    case Con{+x, Nil{}}:
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u = Cd.Out.uses(l, d)
      Li.lin([Rln.Out.w(Cd.Exp.need(x, False{}, t, u)), Rln.Out.w(u), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{2n}}, {==},
        (simple.need.w(x, False{}, t, u, hx),
         ((%Equal.sym(Nat, Rln.Out.w(u), Rln.Out.w(l), Rln.out.uses.m(1n, l, d)) : Le(_, 8n+Rln.Out.w(r)); last.w.le(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)), {==})))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +c = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Li.lin([Rln.Out.w(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, c)), Rln.Out.w(c), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{2n}}, {==},
        (args.one.w(Ma.Op.call_arg{}, x, i, t, c, hx), (call.put.w(Con{y, Nil{}}, f, d, 1n+i, t, r, hy), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +c = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      Li.lin([Rln.Out.w(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, c)), Rln.Out.w(c), List.length(&2, Nt.Exp, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, {==},
        (args.two.w(Ma.Op.call_arg_two{}, x, y, i, t, c, hx, hy), (call.put.w(Con{z, rest}, f, d, 2n+i, t, r, hr), {==})))

def call.put.top(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Call.put(es, f, d, i, t, r)), Nat.max(Nat.max(1n+t, 1n+d), Rto.Out.top(r))):
  match es:
    case Nil{}:
      +m = Nat.max(1n+t, 1n+d)
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Rto.Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Rto.Out.top(l)), Rto.out.uses.top(l, d)) : Le(_, Nat.max(m, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(m, Rto.Out.top(r)))
      max.mono(1n+d, m, Rto.Out.top(r), Rto.Out.top(r), As.max.r(1n+t, 1n+d), K.le.refl(Rto.Out.top(r)))
    case Con{+x, Nil{}}:
      +m = Nat.max(1n+t, 1n+d)
      +hx = K.and.l(Simple(x), True{}, hes)
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u = Cd.Out.uses(l, d)
      +hu : Le(Rto.Out.top(u), Nat.max(m, Rto.Out.top(r))) =
        (%Equal.sym(Nat, Rto.Out.top(u), Nat.max(1n+d, Rto.Out.top(l)), Rto.out.uses.top(l, d)) : Le(_, Nat.max(m, Rto.Out.top(r)));
         %Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(m, Rto.Out.top(r)));
         max.mono(1n+d, m, Rto.Out.top(r), Rto.Out.top(r), As.max.r(1n+t, 1n+d), K.le.refl(Rto.Out.top(r))))
      K.le.trans(Rto.Out.top(Cd.Exp.need(x, False{}, t, u)), Nat.max(1n+t, Rto.Out.top(u)), Nat.max(m, Rto.Out.top(r)),
        simple.need.top(x, False{}, t, u, hx),
        As.max.le(1n+t, Rto.Out.top(u), Nat.max(m, Rto.Out.top(r)),
          K.le.trans(1n+t, m, Nat.max(m, Rto.Out.top(r)), As.max.l(1n+t, 1n+d), As.max.l(m, Rto.Out.top(r))), hu))
    case Con{+x, Con{+y, Nil{}}}:
      +m = Nat.max(1n+t, 1n+d)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +c = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      %Equal.sym(Nat, Rto.Out.top(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, c)), Rto.Out.top(c), args.one.top(Ma.Op.call_arg{}, x, i, t, c, hx)) : Le(_, Nat.max(m, Rto.Out.top(r)))
      call.put.top(Con{y, Nil{}}, f, d, 1n+i, t, r, hy)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +m = Nat.max(1n+t, 1n+d)
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +c = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      K.le.trans(Rto.Out.top(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, c)), Nat.max(1n+t, Rto.Out.top(c)), Nat.max(m, Rto.Out.top(r)),
        args.two.top(Ma.Op.call_arg_two{}, x, y, i, t, c, hx, hy),
        As.max.le(1n+t, Rto.Out.top(c), Nat.max(m, Rto.Out.top(r)),
          K.le.trans(1n+t, m, Nat.max(m, Rto.Out.top(r)), As.max.l(1n+t, 1n+d), As.max.l(m, Rto.Out.top(r))),
          call.put.top(Con{z, rest}, f, d, 2n+i, t, r, hr)))

def goto.put.w(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +wg: Nat,
  +hes: {ExpsSimple(es) == True{} : Bool},
  hg: @+q: Cd.Out -> Le(Rln.Out.w(Cd.Exp.need(g, False{}, t, q)), Nat.add(wg, Rln.Out.w(q)))) ->
  Le(Rln.Out.w(Cd.Goto.put(es, g, n, i, t, r)), Nat.add(Nat.add(6n, wg), Nat.add(Nat.mul(8n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r)))):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      Li.lin([Rln.Out.w(Cd.Exp.need(g, False{}, t, l)), wg, Rln.Out.w(l), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{3n}}}, {==},
        (hg(l), (last.w.one(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), 0n, n, r), {==})))
    case Con{+y, Nil{}}:
      +hy = K.and.l(Simple(y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      Li.lin([Rln.Out.w(Cd.Exp.need(g, False{}, t, q)), wg, Rln.Out.w(q), Rln.Out.w(l), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}, {==},
        (hg(q), (simple.need.w(y, False{}, u, l, hy), (last.w.le(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r), {==}))))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Li.lin([Rln.Out.w(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Rln.Out.w(gt), wg, Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{3n}}}, {==},
        (args.one.w(Ma.Op.arg{}, x, i, t, gt, hx), (goto.put.w(Con{y, Nil{}}, g, n, 1n+i, t, r, wg, hy, hg), {==})))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      Li.lin([Rln.Out.w(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Rln.Out.w(gt), wg, List.length(&2, Nt.Exp, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, {==},
        (args.two.w(Ma.Op.arg_two{}, x, y, i, t, gt, hx, hy), (goto.put.w(Con{z, rest}, g, n, 2n+i, t, r, wg, hr, hg), {==})))

def goto.put.top(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsSimple(es) == True{} : Bool},
  hg: @+q: Cd.Out -> Le(Rto.Out.top(Cd.Exp.need(g, False{}, t, q)), Nat.max(1n+t, Rto.Out.top(q)))) ->
  Le(Rto.Out.top(Cd.Goto.put(es, g, n, i, t, r)), Nat.max(2n+t, Rto.Out.top(r))):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      K.le.trans(Rto.Out.top(Cd.Exp.need(g, False{}, t, l)), Nat.max(1n+t, Rto.Out.top(l)), Nat.max(2n+t, Rto.Out.top(r)),
        hg(l),
        (%Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)) : Le(Nat.max(1n+t, _), Nat.max(2n+t, Rto.Out.top(r)));
         max.mono(1n+t, 2n+t, Rto.Out.top(r), Rto.Out.top(r), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), K.le.refl(Rto.Out.top(r)))))
    case Con{+y, Nil{}}:
      +hy = K.and.l(Simple(y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Rto.Out.top(q), Nat.max(2n+t, Rto.Out.top(r))) =
        K.le.trans(Rto.Out.top(q), Nat.max(1n+u, Rto.Out.top(l)), Nat.max(2n+t, Rto.Out.top(r)),
          simple.need.top(y, False{}, u, l, hy),
          (%Equal.sym(Nat, Rto.Out.top(l), Rto.Out.top(r), Rto.last.top(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)) : Le(Nat.max(1n+u, _), Nat.max(2n+t, Rto.Out.top(r)));
           max.mono(1n+u, 2n+t, Rto.Out.top(r), Rto.Out.top(r), exp.next.le(g, False{}, t), K.le.refl(Rto.Out.top(r)))))
      K.le.trans(Rto.Out.top(Cd.Exp.need(g, False{}, t, q)), Nat.max(1n+t, Rto.Out.top(q)), Nat.max(2n+t, Rto.Out.top(r)),
        hg(q),
        As.max.le(1n+t, Rto.Out.top(q), Nat.max(2n+t, Rto.Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Rto.Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Rto.Out.top(r))), hq))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(Simple(x), Simple(y) && True{}, hes)
      +hy = K.and.r(Simple(x), Simple(y) && True{}, hes)
      +gt = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      %Equal.sym(Nat, Rto.Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, gt)), Rto.Out.top(gt), args.one.top(Ma.Op.arg{}, x, i, t, gt, hx)) : Le(_, Nat.max(2n+t, Rto.Out.top(r)))
      goto.put.top(Con{y, Nil{}}, g, n, 1n+i, t, r, hy, hg)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r1 = K.and.r(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hx = K.and.l(Simple(x), Simple(y) && (Simple(z) && ExpsSimple(rest)), hes)
      +hy = K.and.l(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +hr = K.and.r(Simple(y), Simple(z) && ExpsSimple(rest), r1)
      +gt = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      K.le.trans(Rto.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, gt)), Nat.max(1n+t, Rto.Out.top(gt)), Nat.max(2n+t, Rto.Out.top(r)),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, gt, hx, hy),
        As.max.le(1n+t, Rto.Out.top(gt), Nat.max(2n+t, Rto.Out.top(r)),
          K.le.trans(1n+t, 2n+t, Nat.max(2n+t, Rto.Out.top(r)), K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.l(2n+t, Rto.Out.top(r))),
          goto.put.top(Con{z, rest}, g, n, 2n+i, t, r, hr, hg)))

def exps.need.w(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Exps.need(es, t, r)), Nat.add(Nat.mul(6n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r))):
  match es:
    case Nil{}:
      K.le.refl(Rln.Out.w(r))
    case Con{+e, +rest}:
      +he = K.and.l(Simple(e), ExpsSimple(rest), hes)
      +hr = K.and.r(Simple(e), ExpsSimple(rest), hes)
      +o1 = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      Li.lin([Rln.Out.w(Cd.Exp.need(e, False{}, t, o1)), Rln.Out.w(o1), List.length(&2, Nt.Exp, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==},
        (simple.need.w(e, False{}, t, o1, he), (exps.need.w(rest, Cd.Exp.next(e, False{}, t), r, hr), {==})))

def exps.need.top(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exps.need(es, t, r)), Nat.max(Nat.add(List.length(&2, Nt.Exp, es), t), Rto.Out.top(r))):
  match es:
    case Nil{}:
      As.max.r(t, Rto.Out.top(r))
    case Con{+e, +rest}:
      +he = K.and.l(Simple(e), ExpsSimple(rest), hes)
      +hr = K.and.r(Simple(e), ExpsSimple(rest), hes)
      +u = Cd.Exp.next(e, False{}, t)
      +o1 = Cd.Exps.need(rest, u, r)
      +h1 : Le(Nat.add(List.length(&2, Nt.Exp, rest), u), 1n+Nat.add(List.length(&2, Nt.Exp, rest), t)) =
        Li.lin([List.length(&2, Nt.Exp, rest), u, t], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (exp.next.le(e, False{}, t), {==}))
      +ho1 : Le(Rto.Out.top(o1), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r))) =
        K.le.trans(Rto.Out.top(o1), Nat.max(Nat.add(List.length(&2, Nt.Exp, rest), u), Rto.Out.top(r)),
          Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r)),
          exps.need.top(rest, u, r, hr),
          max.mono(Nat.add(List.length(&2, Nt.Exp, rest), u), 1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r), Rto.Out.top(r), h1, K.le.refl(Rto.Out.top(r))))
      K.le.trans(Rto.Out.top(Cd.Exp.need(e, False{}, t, o1)), Nat.max(1n+t, Rto.Out.top(o1)),
        Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r)),
        simple.need.top(e, False{}, t, o1, he),
        As.max.le(1n+t, Rto.Out.top(o1), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r)),
          K.le.trans(1n+t, 1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Nat.max(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r)),
            Li.lin([List.length(&2, Nt.Exp, rest), t], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}),
            As.max.l(1n+Nat.add(List.length(&2, Nt.Exp, rest), t), Rto.Out.top(r))), ho1))

def fields.put.w(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Fields.put(es, i, t, r)), Nat.add(Nat.mul(6n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r))):
  match es:
    case Nil{}:
      K.le.refl(Rln.Out.w(r))
    case Con{+x, Nil{}}:
      put.w.one(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +o1 = Cd.Fields.put(rest, 2n+i, v, r)
      Li.lin([Rln.Out.w(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, o1)), Rln.Out.w(o1), List.length(&2, Nt.Exp, rest), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==},
        (put.w.le(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, o1), (fields.put.w(rest, 2n+i, v, r), {==})))

def fields.put.top(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Rto.Out.top(Cd.Fields.put(es, i, t, r)) == Rto.Out.top(r) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      Rto.put.top(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      Equal.trans(Nat, Rto.Out.top(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r))),
        Rto.Out.top(Cd.Fields.put(rest, 2n+i, v, r)), Rto.Out.top(r),
        Rto.put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r)),
        fields.put.top(rest, 2n+i, v, r))

def cell.fields.two.other.w(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))), 20n+Rln.Out.w(r)):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, i, q), q, simple.need.true(x, i, q, hx)) : Le(Rln.Out.w(_), 20n+Rln.Out.w(r))
  Li.lin([Rln.Out.w(q), Rln.Out.w(p), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{2n}}, {==},
    (simple.need.w(y, ok, u, p, hy), (put.w.le(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r), {==})))

def cell.fields.two.other.top(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))), Nat.max(2n+i, Rto.Out.top(r))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, p)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, i, q), q, simple.need.true(x, i, q, hx)) : Le(Rto.Out.top(_), Nat.max(2n+i, Rto.Out.top(r)))
  K.le.trans(Rto.Out.top(q), Nat.max(1n+u, Rto.Out.top(p)), Nat.max(2n+i, Rto.Out.top(r)),
    simple.need.top(y, ok, u, p, hy),
    (%Equal.sym(Nat, u, i, simple.next.true(x, i, hx)) : Le(Nat.max(1n+_, Rto.Out.top(p)), Nat.max(2n+i, Rto.Out.top(r)));
     %Equal.sym(Nat, Rto.Out.top(p), Rto.Out.top(r), Rto.put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Rto.Out.top(r)));
     max.mono(1n+i, 2n+i, Rto.Out.top(r), Rto.Out.top(r), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), K.le.refl(Rto.Out.top(r)))))

def cell.fields.two.w(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hx: {Simple(x) == True{} : Bool}, hy: {Simple(y) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)), 20n+Rln.Out.w(r)):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      %Equal.sym(Cd.Out, q, p2, simple.need.true(y, u, p2, hy)) : Le(Rln.Out.w(Cd.Exp.need(x, False{}, i, _)), 20n+Rln.Out.w(r))
      Li.lin([Rln.Out.w(Cd.Exp.need(x, False{}, i, p2)), Rln.Out.w(p2), Rln.Out.w(p1), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{3n}}, {==},
        (simple.need.w(x, False{}, i, p2, hx), (put.w.one(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), 1n, p1), (put.w.le(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r), {==}))))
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
  Le(Rto.Out.top(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)), Nat.max(2n+i, Rto.Out.top(r))):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +q = Cd.Exp.need(y, True{}, u, p2)
      %Equal.sym(Cd.Out, q, p2, simple.need.true(y, u, p2, hy)) : Le(Rto.Out.top(Cd.Exp.need(x, False{}, i, _)), Nat.max(2n+i, Rto.Out.top(r)))
      K.le.trans(Rto.Out.top(Cd.Exp.need(x, False{}, i, p2)), Nat.max(1n+i, Rto.Out.top(p2)), Nat.max(2n+i, Rto.Out.top(r)),
        simple.need.top(x, False{}, i, p2, hx),
        (%Equal.sym(Nat, Rto.Out.top(p2), Rto.Out.top(p1), Rto.put.top(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Rto.Out.top(r)));
         %Equal.sym(Nat, Rto.Out.top(p1), Rto.Out.top(r), Rto.put.top(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)) : Le(Nat.max(1n+i, _), Nat.max(2n+i, Rto.Out.top(r)));
         max.mono(1n+i, 2n+i, Rto.Out.top(r), Rto.Out.top(r), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), K.le.refl(Rto.Out.top(r)))))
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
  Le(Rln.Out.w(Cd.Cell.put(ty, es, n, r)), Nat.add(8n, Nat.add(Nat.mul(12n, List.length(&2, Nt.Exp, es)), Rln.Out.w(r)))):
  match es hes:
    case Con{+x, Con{+y, Nil{}}} +h2:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, h2)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, h2))
      Li.lin([Rln.Out.w(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, n, g)), Rln.Out.w(g), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.v{2n}}, {==},
        (cell.fields.two.w(ty, x, y, n, g, hx, hy),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==})))
    case Nil{} _:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, n, g), Cd.Exps.need(Nil{}, n, Cd.Fields.put(Nil{}, 0n, n, g)), cell.fields.other.eq(Nil{}, ty, n, g, {==})) : Le(Rln.Out.w(_), 8n+Rln.Out.w(r))
      give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
    case Con{+x, Nil{}} h1:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, Cd.Fields.put(es0, 0n, n, g)), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Rln.Out.w(_), 20n+Rln.Out.w(r))
      +fp = Cd.Fields.put(es0, 0n, n, g)
      Li.lin([Rln.Out.w(Cd.Exps.need(es0, n, fp)), Rln.Out.w(fp), Rln.Out.w(g), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{3n}}, {==},
        (exps.need.w(es0, n, fp, h1), (fields.put.w(es0, 0n, n, g),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==}))))
    case Con{+x, Con{+y, Con{+z, +rest}}} h3:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +k = List.length(&2, Nt.Exp, es0)
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, Cd.Fields.put(es0, 0n, n, g)), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Rln.Out.w(_), Nat.add(8n, Nat.add(Nat.mul(12n, k), Rln.Out.w(r))))
      +fp = Cd.Fields.put(es0, 0n, n, g)
      Li.lin([Rln.Out.w(Cd.Exps.need(es0, n, fp)), Rln.Out.w(fp), Rln.Out.w(g), k, Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{3n}}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{3n}}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==},
        (exps.need.w(es0, n, fp, h3), (fields.put.w(es0, 0n, n, g),
         (give.w.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r), {==}))))

def cell.put.top(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +hes: {ExpsSimple(es) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Cell.put(ty, es, n, r)), Nat.max(Nat.max(1n+n, Nat.add(List.length(&2, Nt.Exp, es), n)), Rto.Out.top(r))):
  match es hes:
    case Con{+x, Con{+y, Nil{}}} +h2:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = Rto.give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +hx = K.and.l(Simple(x), Simple(y) && True{}, h2)
      +hy = K.and.l(Simple(y), True{}, K.and.r(Simple(x), Simple(y) && True{}, h2))
      K.le.trans(Rto.Out.top(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, n, g)), Nat.max(2n+n, Rto.Out.top(g)), Nat.max(Nat.max(1n+n, 2n+n), Rto.Out.top(r)),
        cell.fields.two.top(ty, x, y, n, g, hx, hy),
        (%Equal.sym(Nat, Rto.Out.top(g), Nat.max(1n+n, Rto.Out.top(r)), eg) : Le(Nat.max(2n+n, _), Nat.max(Nat.max(1n+n, 2n+n), Rto.Out.top(r)));
         As.max.le(2n+n, Nat.max(1n+n, Rto.Out.top(r)), Nat.max(Nat.max(1n+n, 2n+n), Rto.Out.top(r)),
           K.le.trans(2n+n, Nat.max(1n+n, 2n+n), Nat.max(Nat.max(1n+n, 2n+n), Rto.Out.top(r)), As.max.r(1n+n, 2n+n), As.max.l(Nat.max(1n+n, 2n+n), Rto.Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, 2n+n), Rto.Out.top(r), Rto.Out.top(r), As.max.l(1n+n, 2n+n), K.le.refl(Rto.Out.top(r))))))
    case Nil{} _:
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = Rto.give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, n, g), Cd.Exps.need(Nil{}, n, Cd.Fields.put(Nil{}, 0n, n, g)), cell.fields.other.eq(Nil{}, ty, n, g, {==})) : Le(Rto.Out.top(_), Nat.max(Nat.max(1n+n, n), Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(g), Nat.max(1n+n, Rto.Out.top(r)), eg) : Le(_, Nat.max(Nat.max(1n+n, n), Rto.Out.top(r)))
      max.mono(1n+n, Nat.max(1n+n, n), Rto.Out.top(r), Rto.Out.top(r), As.max.l(1n+n, n), K.le.refl(Rto.Out.top(r)))
    case Con{+x, Nil{}} h1:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = Rto.give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +fp = Cd.Fields.put(es0, 0n, n, g)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, fp), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Rto.Out.top(_), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)))
      K.le.trans(Rto.Out.top(Cd.Exps.need(es0, n, fp)), Nat.max(1n+n, Rto.Out.top(fp)), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)),
        exps.need.top(es0, n, fp, h1),
        (%Equal.sym(Nat, Rto.Out.top(fp), Rto.Out.top(g), fields.put.top(es0, 0n, n, g)) : Le(Nat.max(1n+n, _), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)));
         %Equal.sym(Nat, Rto.Out.top(g), Nat.max(1n+n, Rto.Out.top(r)), eg) : Le(Nat.max(1n+n, _), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)));
         As.max.le(1n+n, Nat.max(1n+n, Rto.Out.top(r)), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)),
           K.le.trans(1n+n, Nat.max(1n+n, 1n+n), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(r)), As.max.l(1n+n, 1n+n), As.max.l(Nat.max(1n+n, 1n+n), Rto.Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, 1n+n), Rto.Out.top(r), Rto.Out.top(r), As.max.l(1n+n, 1n+n), K.le.refl(Rto.Out.top(r))))))
    case Con{+x, Con{+y, Con{+z, +rest}}} h3:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +k = List.length(&2, Nt.Exp, es0)
      +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +eg = Rto.give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(k)}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
      +m0 = Nat.add(3n+List.length(&2, Nt.Exp, rest), n)
      +fp = Cd.Fields.put(es0, 0n, n, g)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, n, g), Cd.Exps.need(es0, n, fp), cell.fields.other.eq(es0, ty, n, g, {==})) : Le(Rto.Out.top(_), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)))
      K.le.trans(Rto.Out.top(Cd.Exps.need(es0, n, fp)), Nat.max(m0, Rto.Out.top(fp)), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)),
        exps.need.top(es0, n, fp, h3),
        (%Equal.sym(Nat, Rto.Out.top(fp), Rto.Out.top(g), fields.put.top(es0, 0n, n, g)) : Le(Nat.max(m0, _), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)));
         %Equal.sym(Nat, Rto.Out.top(g), Nat.max(1n+n, Rto.Out.top(r)), eg) : Le(Nat.max(m0, _), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)));
         As.max.le(m0, Nat.max(1n+n, Rto.Out.top(r)), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)),
           K.le.trans(m0, Nat.max(1n+n, m0), Nat.max(Nat.max(1n+n, m0), Rto.Out.top(r)), As.max.r(1n+n, m0), As.max.l(Nat.max(1n+n, m0), Rto.Out.top(r))),
           max.mono(1n+n, Nat.max(1n+n, m0), Rto.Out.top(r), Rto.Out.top(r), As.max.l(1n+n, m0), K.le.refl(Rto.Out.top(r))))))

# Select instruction combinators (words + top)
# --------------------------------------------

def load0.put.w(k: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{k, 0n}, d, t, r)), 14n+Rln.Out.w(r)):
  match k hk:
    case Nt.Exp.loc{+j} _:
      Li.lin([Rln.Out.w(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, d, r)), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{1n}}, {==},
        (give.w.one(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, d, r), {==}))
    case Nt.Exp.imm{+w} _:
      Li.lin([Rln.Out.w(Cd.Load.put(Cd.Wd.ref(w), 0n, d, r)), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{1n}}, {==},
        (give.w.le(Ma.Op.load{}, Cd.Wd.ref(w), Cd.Num(0n), d, r), {==}))
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      +o1 = Cd.Load.put(Cd.Ref.local{t}, 0n, d, r)
      Li.lin([Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1)), Rln.Out.w(o1), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{2n}}, {==},
        (simple.put.w(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1, hlt), (give.w.le(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(0n), d, r), {==})))
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.imm{w}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.reg{j}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k0}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.load{x, k0}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.field{k0, x, j}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.field{k0, x, j}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.byte{x, y}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.field{k0, x, i} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k0, x, i}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Rln.Out.w(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, 0n}, d, t, r)), 14n+Rln.Out.w(r)), hf)

def load0.put.top(k: Nt.Exp, +t: Nat, +r: Cd.Out, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{k, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))):
  match k hk:
    case Nt.Exp.loc{+j} _:
      Li.eq.le(Rto.Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, t, r)), Nat.max(1n+t, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Ref.cell{j, 0n}, Cd.Ref.any{}, t, r))
    case Nt.Exp.imm{+w} _:
      Li.eq.le(Rto.Out.top(Cd.Load.put(Cd.Wd.ref(w), 0n, t, r)), Nat.max(1n+t, Rto.Out.top(r)), Rto.give.top(Ma.Op.load{}, Cd.Wd.ref(w), Cd.Num(0n), t, r))
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i} hlt:
      +o1 = Cd.Load.put(Cd.Ref.local{t}, 0n, t, r)
      K.le.trans(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1)), Nat.max(1n+t, Rto.Out.top(o1)), Nat.max(1n+t, Rto.Out.top(r)),
        simple.put.top(Nt.Exp.load{Nt.Exp.loc{j}, i}, t, t, o1, hlt),
        (%Equal.sym(Nat, Rto.Out.top(o1), Nat.max(1n+t, Rto.Out.top(r)), Rto.give.top(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(0n), t, r)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Rto.Out.top(r)));
         As.max.le(1n+t, Nat.max(1n+t, Rto.Out.top(r)), Nat.max(1n+t, Rto.Out.top(r)), As.max.l(1n+t, Rto.Out.top(r)), K.le.refl(Nat.max(1n+t, Rto.Out.top(r))))))
    case Nt.Exp.reg{i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.reg{i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.imm{w}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.imm{w}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.reg{j}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.reg{j}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.load{x, k0}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.load{x, k0}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.field{k0, x, j}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.field{k0, x, j}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.byte{x, y}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.byte{x, y}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.op{o, x, y}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.op{o, x, y}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.field{k0, x, i} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.field{k0, x, i}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.byte{x, y} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.byte{x, y}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.op{o, x, y} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.op{o, x, y}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)
    case Nt.Exp.if{o, x, y, a, b} hf:
      K.ff(Le(Rto.Out.top(Cd.Exp.put(Nt.Exp.load{Nt.Exp.if{o, x, y, a, b}, 0n}, t, t, r)), Nat.max(1n+t, Rto.Out.top(r))), hf)

def exp.code.need.w(+e: Nt.Exp, +t: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Exp.need(Sl.Exp.code(e), False{}, t, r)), 40n+Rln.Out.w(r)):
  +u = Cd.Exp.next(e, True{}, t)
  +ok = Cd.Exp.ok2(e, True{}, t)
  +m = Cd.Exp.put(e, t, t, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.load{e, 0n}, t, t, g)
  +q = Cd.Steps.put(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Sl.Exp.any(), ok)), q, Cd.Exp.put(Sl.Exp.any(), u, u, q))
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, he)) :
    Le(Rln.Out.w(Bool.pick(Cd.Out, _, p, Cd.Exp.put(e, t, t, p))), 40n+Rln.Out.w(r))
  Li.lin([Rln.Out.w(q), Rln.Out.w(h), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n40()}, Li.Ex.v{4n}}, {==},
    (test.steps.w.le(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
     (load0.put.w(e, t, t, g, he),
      (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(r), m)),
       (simple.put.w(e, t, t, r, he), {==})))))

def exp.code.need.top(+e: Nt.Exp, +t: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Exp.need(Sl.Exp.code(e), False{}, t, r)), Nat.max(1n+t, Rto.Out.top(r))):
  +u = Cd.Exp.next(e, True{}, t)
  +ok = Cd.Exp.ok2(e, True{}, t)
  +m = Cd.Exp.put(e, t, t, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.load{e, 0n}, t, t, g)
  +q = Cd.Steps.put(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Sl.Exp.any(), ok)), q, Cd.Exp.put(Sl.Exp.any(), u, u, q))
  %Equal.sym(Bool, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})), True{}, simple.place.true(e, he)) :
    Le(Rto.Out.top(Bool.pick(Cd.Out, _, p, Cd.Exp.put(e, t, t, p))), Nat.max(1n+t, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(q), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(Nt.Test.ptr{}, Cd.Exp.ref(e, True{}, t), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) :
    Le(_, Nat.max(1n+t, Rto.Out.top(r)))
  K.le.trans(Rto.Out.top(h), Nat.max(1n+t, Rto.Out.top(g)), Nat.max(1n+t, Rto.Out.top(r)),
    load0.put.top(e, t, g, he),
    (%Equal.sym(Nat, Rto.Out.top(g), Rto.Out.top(m), Rto.go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+t, _), Nat.max(1n+t, Rto.Out.top(r)));
     K.le.trans(Nat.max(1n+t, Rto.Out.top(m)), Nat.max(1n+t, Nat.max(1n+t, Rto.Out.top(r))), Nat.max(1n+t, Rto.Out.top(r)),
       max.mono(1n+t, 1n+t, Rto.Out.top(m), Nat.max(1n+t, Rto.Out.top(r)), K.le.refl(1n+t), simple.put.top(e, t, t, r, he)),
       As.max.le(1n+t, Nat.max(1n+t, Rto.Out.top(r)), Nat.max(1n+t, Rto.Out.top(r)), As.max.l(1n+t, Rto.Out.top(r)), K.le.refl(Nat.max(1n+t, Rto.Out.top(r)))))))

def ins.stuck.w(+n: Nat, +r: Cd.Out) -> Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), n, r)), 6n+Rln.Out.w(r)):
  put.w.one(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 0n, r)

def ins.stuck.top(+n: Nat, +r: Cd.Out) -> {Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)) == Rto.Out.top(r) : Nat}:
  Rto.put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, r)

def ins.give.w(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.give(e, k), n, r)), 36n+Rln.Out.w(r)):
  goto.put.w([e, k], Nt.Exp.load{k, 0n}, Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r, 14n,
    K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==})),
    +q => load0.put.w(k, n, n, q, hk))

def ins.give.top(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.give(e, k), n, r)), Nat.max(2n+n, Rto.Out.top(r))):
  goto.put.top([e, k], Nt.Exp.load{k, 0n}, Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r,
    K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==})),
    +q => load0.put.top(k, n, q, hk))

def ins.if.simple.w(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +wa: Nat, +wb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Rln.Out.w(Cd.Ins.code(a, n, q)), Nat.add(wa, Rln.Out.w(q))),
  hb: Le(Rln.Out.w(Cd.Ins.code(b, n, r)), Nat.add(wb, Rln.Out.w(r)))) ->
  Le(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r)), Nat.add(Nms.n22(), Nat.add(wa, Nat.add(wb, Rln.Out.w(r))))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Rln.Out.w(_), Nat.add(Nms.n22(), Nat.add(wa, Nat.add(wb, Rln.Out.w(r)))))
  Li.lin([Rln.Out.w(qy), Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(m), Rln.Out.w(r), wa, wb],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}}}, {==},
    (simple.need.w(y, ok, u, st, hy),
     (test.steps.w.le(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
      (ha(m), (hb, {==})))))

def ins.if.simple.top(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Rto.Out.top(Cd.Ins.code(a, n, q)), Nat.max(ta, Rto.Out.top(q))),
  hb: Le(Rto.Out.top(Cd.Ins.code(b, n, r)), Nat.max(tb, Rto.Out.top(r)))) ->
  Le(Rto.Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r)), Nat.max(Nat.max(1n+n, Nat.max(ta, tb)), Rto.Out.top(r))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  +M = Nat.max(1n+n, Nat.max(ta, tb))
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Rto.Out.top(_), Nat.max(M, Rto.Out.top(r)))
  +hh : Le(Rto.Out.top(h), Nat.max(M, Rto.Out.top(r))) =
    K.le.trans(Rto.Out.top(h), Nat.max(ta, Rto.Out.top(m)), Nat.max(M, Rto.Out.top(r)), ha(m),
      As.max.le(ta, Rto.Out.top(m), Nat.max(M, Rto.Out.top(r)),
        K.le.trans(ta, M, Nat.max(M, Rto.Out.top(r)), K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(1n+n, Nat.max(ta, tb))), As.max.l(M, Rto.Out.top(r))),
        K.le.trans(Rto.Out.top(m), Nat.max(tb, Rto.Out.top(r)), Nat.max(M, Rto.Out.top(r)), hb,
          max.mono(tb, M, Rto.Out.top(r), Rto.Out.top(r), K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(1n+n, Nat.max(ta, tb))), K.le.refl(Rto.Out.top(r))))))
  K.le.trans(Rto.Out.top(qy), Nat.max(1n+u, Rto.Out.top(st)), Nat.max(M, Rto.Out.top(r)),
    simple.need.top(y, ok, u, st, hy),
    (%Equal.sym(Nat, u, n, simple.next.true(x, n, hx)) : Le(Nat.max(1n+_, Rto.Out.top(st)), Nat.max(M, Rto.Out.top(r)));
     %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+n, _), Nat.max(M, Rto.Out.top(r)));
     As.max.le(1n+n, Rto.Out.top(h), Nat.max(M, Rto.Out.top(r)),
       K.le.trans(1n+n, M, Nat.max(M, Rto.Out.top(r)), As.max.l(1n+n, Nat.max(ta, tb)), As.max.l(M, Rto.Out.top(r))), hh)))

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
  Le(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, n, r)), 106n+Rln.Out.w(r)):
  +es = Sl.Call.words(d, f, x, k)
  hgo : @+q: Cd.Out -> Le(Rln.Out.w(Cd.Ins.code(Nt.Ins.goto{Sl.Exp.code(f), es}, n, q)), 78n+Rln.Out.w(q)) =
    +q => Li.lin([Rln.Out.w(Cd.Goto.put(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q)), List.length(&2, Nt.Exp, es), Rln.Out.w(q)],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n46()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}},
       Li.Hy{8n, Li.Ex.v{1n}, Li.Ex.k{4n}}],
      Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n78()}, Li.Ex.v{2n}}, {==},
      (goto.put.w(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q, Nms.n40(),
         call.words.simple(d, f, x, k, hf, hx, hk), +q0 => exp.code.need.w(f, n, q0, hf)),
       (call.words.len(d, f, x, k), {==})))
  ins.if.simple.w(Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck(), n, r, Nms.n78(), 6n, hf, {==}, hgo, ins.stuck.w(n, r))

def ins.app.other.top(+d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}, n, r)), Nat.max(2n+n, Rto.Out.top(r))):
  +es = Sl.Call.words(d, f, x, k)
  hgo : @+q: Cd.Out -> Le(Rto.Out.top(Cd.Ins.code(Nt.Ins.goto{Sl.Exp.code(f), es}, n, q)), Nat.max(2n+n, Rto.Out.top(q))) =
    +q => goto.put.top(es, Sl.Exp.code(f), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, q,
      call.words.simple(d, f, x, k, hf, hx, hk), +q0 => exp.code.need.top(f, n, q0, hf))
  +hst : Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)), Nat.max(2n+n, Rto.Out.top(r))) =
    (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, r)), Rto.Out.top(r), ins.stuck.top(n, r)) : Le(_, Nat.max(2n+n, Rto.Out.top(r)));
     As.max.r(2n+n, Rto.Out.top(r)))
  K.le.trans(Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck()}, n, r)),
    Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Rto.Out.top(r)), Nat.max(2n+n, Rto.Out.top(r)),
    ins.if.simple.top(Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), es}, Sl.Ins.stuck(), n, r, 2n+n, 2n+n, hf, {==}, hgo, hst),
    max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Rto.Out.top(r), Rto.Out.top(r),
      As.max.le(1n+n, Nat.max(2n+n, 2n+n), 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.le(2n+n, 2n+n, 2n+n, K.le.refl(2n+n), K.le.refl(2n+n))),
      K.le.refl(Rto.Out.top(r))))

def ins.app.imm.w(w: Nt.Wd, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.app(d, Nt.Exp.imm{w}, x, k), n, r)), 106n+Rln.Out.w(r)):
  Vw.wd.at.f(10n, Nt.Ins, w, u => Sl.Ins.app(d, Nt.Exp.imm{u}, x, k),
    +u => Nt.Ins.if{Nt.Test.fun{}, Nt.Exp.imm{u}, Sl.Exp.any(),
      Nt.Ins.goto{Sl.Exp.code(Nt.Exp.imm{u}), Sl.Call.words(d, Nt.Exp.imm{u}, x, k)}, Sl.Ins.stuck()},
    _ => o => Le(Rln.Out.w(Cd.Ins.code(o, n, r)), 106n+Rln.Out.w(r)),
    u => ins.app.other.w(d, Nt.Exp.imm{u}, x, k, n, r, {==}, hx, hk), {==},
    +g =>
      +f = {Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp}
      +es = Sl.Call.words(d, f, x, k)
      Li.lin([Rln.Out.w(Cd.Goto.put(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)), List.length(&2, Nt.Exp, es), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}},
         Li.Hy{8n, Li.Ex.v{1n}, Li.Ex.k{4n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.v{2n}}, {==},
        (goto.put.w(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, 6n,
           call.words.simple(d, f, x, k, {==}, hx, hk), +q0 => simple.need.w(f, False{}, n, q0, {==})),
         (call.words.len(d, f, x, k), {==}))))

def ins.app.imm.top(w: Nt.Wd, +d: Bool, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.app(d, Nt.Exp.imm{w}, x, k), n, r)), Nat.max(2n+n, Rto.Out.top(r))):
  Vw.wd.at.f(10n, Nt.Ins, w, u => Sl.Ins.app(d, Nt.Exp.imm{u}, x, k),
    +u => Nt.Ins.if{Nt.Test.fun{}, Nt.Exp.imm{u}, Sl.Exp.any(),
      Nt.Ins.goto{Sl.Exp.code(Nt.Exp.imm{u}), Sl.Call.words(d, Nt.Exp.imm{u}, x, k)}, Sl.Ins.stuck()},
    _ => o => Le(Rto.Out.top(Cd.Ins.code(o, n, r)), Nat.max(2n+n, Rto.Out.top(r))),
    u => ins.app.other.top(d, Nt.Exp.imm{u}, x, k, n, r, {==}, hx, hk), {==},
    +g =>
      +f = {Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp}
      +es = Sl.Call.words(d, f, x, k)
      goto.put.top(es, f, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r,
        call.words.simple(d, f, x, k, {==}, hx, hk), +q0 => simple.need.top(f, False{}, n, q0, {==})))

def ins.app.w(+d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +hf: {Simple(f) == True{} : Bool}, +hx: {Simple(x) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.app(d, f, x, k), n, r)), 106n+Rln.Out.w(r)):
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
  Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.app(d, f, x, k), n, r)), Nat.max(2n+n, Rto.Out.top(r))):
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
  Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)), 162n+Rln.Out.w(r)):
  +ek = K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==}))
  +h2 : Le(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)), 104n+Rln.Out.w(r)) =
    ins.if.simple.w(Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}, n, r, Nms.n62(), Nms.n20(), he, {==},
      +q => goto.put.w([e, k], Sl.Exp.code(e), Cd.Word32.k{U32.from_nat(2n)}, 0n, n, q, Nms.n40(), ek, +q0 => exp.code.need.w(e, n, q0, he)),
      jump.put.w([e, k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.eval()}}, 0n, n, r, ek))
  ins.if.simple.w(Nt.Test.data{}, e, Sl.Exp.any(), Sl.Ins.give(e, k),
    Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}},
    n, r, Nms.n36(), Nms.n104(), he, {==}, +q => ins.give.w(e, k, n, q, he, hk), h2)

def ins.eval.top(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +hk: {Simple(k) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)), Nat.max(2n+n, Rto.Out.top(r))):
  +ek = K.and.i(Simple(e), Simple(k) && True{}, he, K.and.i(Simple(k), True{}, hk, {==}))
  +h20 = ins.if.simple.top(Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]},
    n, r, 2n+n, 2n+n, he, {==},
    +q => goto.put.top([e, k], Sl.Exp.code(e), Cd.Word32.k{U32.from_nat(2n)}, 0n, n, q, ek, +q0 => exp.code.need.top(e, n, q0, he)),
    jump.put.top([e, k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.eval()}}, 0n, n, r, ek))
  +hm2 : Le(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n) =
    As.max.le(1n+n, Nat.max(2n+n, 2n+n), 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.le(2n+n, 2n+n, 2n+n, K.le.refl(2n+n), K.le.refl(2n+n)))
  +h2 : Le(Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)), Nat.max(2n+n, Rto.Out.top(r))) =
    K.le.trans(Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r)),
      Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Rto.Out.top(r)), Nat.max(2n+n, Rto.Out.top(r)),
      h20, max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Rto.Out.top(r), Rto.Out.top(r), hm2, K.le.refl(Rto.Out.top(r))))
  K.le.trans(Rto.Out.top(Cd.Ins.code(Sl.Ins.eval(e, k), n, r)),
    Nat.max(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), Rto.Out.top(r)), Nat.max(2n+n, Rto.Out.top(r)),
    ins.if.simple.top(Nt.Test.data{}, e, Sl.Exp.any(), Sl.Ins.give(e, k),
      Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}},
      n, r, 2n+n, 2n+n, he, {==}, +q => ins.give.top(e, k, n, q, he, hk), h2),
    max.mono(Nat.max(1n+n, Nat.max(2n+n, 2n+n)), 2n+n, Rto.Out.top(r), Rto.Out.top(r), hm2, K.le.refl(Rto.Out.top(r))))

def ins.fix1.w(+o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +rt: Nat, +d: Nt.Ins, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +ha: {Simple(a) == True{} : Bool}) ->
  Le(Rln.Out.w(Cd.Ins.code(Nt.Ins.fix{o, e, Sl.Exp.any(), a, rt, [e], d}, n, r)), 61n+Rln.Out.w(Cd.Ins.code(d, 1n+n, r))):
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
  %Equal.sym(Cd.Out, Cd.Exp.need(e, True{}, n, qy), qy, simple.need.true(e, n, qy, he)) : Le(Rln.Out.w(_), 61n+Rln.Out.w(q))
  Li.lin([Rln.Out.w(qy), Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(tst), Rln.Out.w(ret), Rln.Out.w(q)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{5n}}},
     Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{6n}}},
     Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{7n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.v{7n}}, {==},
    (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
     (test.steps.w.le(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h), Cd.Out.count(m), h),
      (simple.put.w(a, n, n, g, ha),
       (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(q), m)),
        (call.put.w([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst, K.and.i(Simple(e), True{}, he, {==})),
         (test.w.le(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret),
          (put.w.one(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), 0n, q), {==}))))))))

def ins.fix1.top(+o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +rt: Nat, +d: Nt.Ins, +n: Nat, +r: Cd.Out,
  +he: {Simple(e) == True{} : Bool}, +ha: {Simple(a) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Nt.Ins.fix{o, e, Sl.Exp.any(), a, rt, [e], d}, n, r)), Nat.max(1n+n, Rto.Out.top(Cd.Ins.code(d, 1n+n, r)))):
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
  %Equal.sym(Cd.Out, Cd.Exp.need(e, True{}, n, qy), qy, simple.need.true(e, n, qy, he)) : Le(Rto.Out.top(_), Nat.max(1n+n, Rto.Out.top(q)))
  +htst : {Rto.Out.top(tst) == Rto.Out.top(q) : Nat} =
    Equal.trans(Nat, Rto.Out.top(tst), Rto.Out.top(ret), Rto.Out.top(q),
      Rto.test.top(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), ret),
      Rto.put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
  +hm : Le(Rto.Out.top(m), Nat.max(1n+n, Rto.Out.top(q))) =
    K.le.trans(Rto.Out.top(m), Nat.max(Nat.max(1n+n, 1n+n), Rto.Out.top(tst)), Nat.max(1n+n, Rto.Out.top(q)),
      call.put.top([e], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{rt}}, Cd.Word32.k{0}}, n, 0n, n, tst, K.and.i(Simple(e), True{}, he, {==})),
      (%Equal.sym(Nat, Rto.Out.top(tst), Rto.Out.top(q), htst) : Le(Nat.max(Nat.max(1n+n, 1n+n), _), Nat.max(1n+n, Rto.Out.top(q)));
       max.mono(Nat.max(1n+n, 1n+n), 1n+n, Rto.Out.top(q), Rto.Out.top(q), As.max.le(1n+n, 1n+n, 1n+n, K.le.refl(1n+n), K.le.refl(1n+n)), K.le.refl(Rto.Out.top(q)))))
  +hh : Le(Rto.Out.top(h), Nat.max(1n+n, Rto.Out.top(q))) =
    K.le.trans(Rto.Out.top(h), Nat.max(1n+n, Rto.Out.top(g)), Nat.max(1n+n, Rto.Out.top(q)),
      simple.put.top(a, n, n, g, ha),
      (%Equal.sym(Nat, Rto.Out.top(g), Rto.Out.top(m), Rto.go.top(Cd.Out.count(q), m)) : Le(Nat.max(1n+n, _), Nat.max(1n+n, Rto.Out.top(q)));
       As.max.le(1n+n, Rto.Out.top(m), Nat.max(1n+n, Rto.Out.top(q)), As.max.l(1n+n, Rto.Out.top(q)), hm)))
  K.le.trans(Rto.Out.top(qy), Nat.max(1n+u, Rto.Out.top(st)), Nat.max(1n+n, Rto.Out.top(q)),
    simple.need.top(Sl.Exp.any(), ok, u, st, {==}),
    (%Equal.sym(Nat, u, n, simple.next.true(e, n, he)) : Le(Nat.max(1n+_, Rto.Out.top(st)), Nat.max(1n+n, Rto.Out.top(q)));
     %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+n, _), Nat.max(1n+n, Rto.Out.top(q)));
     As.max.le(1n+n, Rto.Out.top(h), Nat.max(1n+n, Rto.Out.top(q)), As.max.l(1n+n, Rto.Out.top(q)), hh)))

def exp.flag.put.w(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Exp.put(Sl.Exp.flag(Nt.Exp.loc{l}), d, d, r)), 32n+Rln.Out.w(r)):
  +m = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(False{})}}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(True{})}}, d, d, g)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  Li.lin([Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.v{4n}}, {==},
    (test.steps.w.le(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
     (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(True{})}), d, g),
      (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(r), m)),
       (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(False{})}), d, r), {==})))))

def exp.flag.put.top(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Rto.Out.top(Cd.Exp.put(Sl.Exp.flag(Nt.Exp.loc{l}), d, d, r)), Nat.max(1n+d, Rto.Out.top(r))):
  +m = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(False{})}}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +h = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.lab{Cd0.Name.quan(True{})}}, d, d, g)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(Nt.Test.pair{Bk.Quan.Q0{}}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(h), Nat.max(1n+d, Rto.Out.top(g)), Rto.give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(True{})}), Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(g), Rto.Out.top(m), Rto.go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(m), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.lab{Cd0.Name.quan(False{})}), Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
  As.max.le(1n+d, Nat.max(1n+d, Rto.Out.top(r)), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), K.le.refl(Nat.max(1n+d, Rto.Out.top(r))))

def ins.fields.w(cnt: Nat, +k: List<&2, Word(8n)>, +l: Nat, +i: Nat, +c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Ins.code(Sl.Ins.fields(cnt, k, Nt.Exp.loc{l}, i, c), n, r)), Nat.add(Nat.mul(Nms.n36(), cnt), Rln.Out.w(Cd.Ins.code(c, Nat.add(cnt, n), r)))):
  match cnt:
    case 0n:
      K.le.refl(Rln.Out.w(Cd.Ins.code(c, n, r)))
    case 1n+(+p):
      +o1 = Cd.Ins.code(Sl.Ins.fields(p, k, Nt.Exp.loc{l}, 1n+i, c), 1n+n, r)
      +ih = ins.fields.w(p, k, l, 1n+i, c, 1n+n, r)
      +eq : {Nat.add(p, 1n+n) == 1n+Nat.add(p, n) : Nat} = K.add.succ(p, n)
      +ih2 : Le(Rln.Out.w(o1), Nat.add(Nat.mul(Nms.n36(), p), Rln.Out.w(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))) =
        (%eq : Le(Rln.Out.w(o1), Nat.add(Nat.mul(Nms.n36(), p), Rln.Out.w(Cd.Ins.code(c, _, r)))); ih)
      Li.lin([Rln.Out.w(Cd.Field.put(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1)), Rln.Out.w(o1), p, Rln.Out.w(Cd.Ins.code(c, 1n+Nat.add(p, n), r))],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n36()}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{Nms.n36(), Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n36(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==},
        (field.w.le(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1), (ih2, {==})))

def ins.fields.top(cnt: Nat, +k: List<&2, Word(8n)>, +l: Nat, +i: Nat, +c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Rto.Out.top(Cd.Ins.code(Sl.Ins.fields(cnt, k, Nt.Exp.loc{l}, i, c), n, r)), Nat.max(Nat.add(cnt, n), Rto.Out.top(Cd.Ins.code(c, Nat.add(cnt, n), r)))):
  match cnt:
    case 0n:
      As.max.r(n, Rto.Out.top(Cd.Ins.code(c, n, r)))
    case 1n+(+p):
      +o1 = Cd.Ins.code(Sl.Ins.fields(p, k, Nt.Exp.loc{l}, 1n+i, c), 1n+n, r)
      +eq : {Nat.add(p, 1n+n) == 1n+Nat.add(p, n) : Nat} = K.add.succ(p, n)
      +ih : Le(Rto.Out.top(o1), Nat.max(1n+Nat.add(p, n), Rto.Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))) =
        (%eq : Le(Rto.Out.top(o1), Nat.max(_, Rto.Out.top(Cd.Ins.code(c, _, r)))); ins.fields.top(p, k, l, 1n+i, c, 1n+n, r))
      K.le.trans(Rto.Out.top(Cd.Field.put(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1)),
        Nat.max(1n+n, Rto.Out.top(o1)), Nat.max(1n+Nat.add(p, n), Rto.Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
        Rto.field.top(Nt.Special.of(k), i, Cd.Ref.local{l}, n, o1),
        As.max.le(1n+n, Rto.Out.top(o1), Nat.max(1n+Nat.add(p, n), Rto.Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
          K.le.trans(1n+n, 1n+Nat.add(p, n), Nat.max(1n+Nat.add(p, n), Rto.Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r))),
            Li.lin([p, n], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}),
            As.max.l(1n+Nat.add(p, n), Rto.Out.top(Cd.Ins.code(c, 1n+Nat.add(p, n), r)))), ih))

# Tree expressions (Exp.tree, Exp.half) and Arm.ins
# -------------------------------------------------

def exp.tree.put.w(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Exp.put(Sl.Exp.tree(Nt.Exp.loc{l}), d, d, r)), 100n+Rln.Out.w(r)):
  +m = Cd.Exp.put(Nt.Exp.loc{l}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +im = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}}, d, d, g)
  +ig = Cd.Go(Cd.Out.count(g), im)
  +ih = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}}, d, d, ig)
  +ist = Cd.Steps.put(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)
  +h = Cd.Give(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  Li.lin([Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(ist), Rln.Out.w(ih), Rln.Out.w(ig), Rln.Out.w(im), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{5n}}},
     Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{6n}}},
     Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{7n}}},
     Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{8n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n100()}, Li.Ex.v{8n}}, {==},
    (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
     (give.w.one(Ma.Op.count{}, Cd.Ref.local{l}, d, ist),
      (test.steps.w.le(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1})), Cd.Out.count(ih), Cd.Out.count(im), ih),
       (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}), d, ig),
        (Li.eq.le(Rln.Out.w(ig), 4n+Rln.Out.w(im), Rln.go.m(1n, Cd.Out.count(g), im)),
         (give.w.one(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}), d, g),
          (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.local{l}, d, r), {==})))))))))

def exp.tree.put.top(+l: Nat, +d: Nat, +r: Cd.Out) ->
  Le(Rto.Out.top(Cd.Exp.put(Sl.Exp.tree(Nt.Exp.loc{l}), d, d, r)), Nat.max(1n+d, Rto.Out.top(r))):
  +m = Cd.Exp.put(Nt.Exp.loc{l}, d, d, r)
  +g = Cd.Go(Cd.Out.count(r), m)
  +im = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}}, d, d, g)
  +ig = Cd.Go(Cd.Out.count(g), im)
  +ih = Cd.Exp.put(Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}}, d, d, ig)
  +ist = Cd.Steps.put(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)
  +h = Cd.Give(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)
  +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
  +em : {Rto.Out.top(m) == Nat.max(1n+d, Rto.Out.top(r)) : Nat} = Rto.give.top(Ma.Op.move{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, r)
  +eg : {Rto.Out.top(g) == Nat.max(1n+d, Rto.Out.top(r)) : Nat} = Equal.trans(Nat, Rto.Out.top(g), Rto.Out.top(m), Nat.max(1n+d, Rto.Out.top(r)), Rto.go.top(Cd.Out.count(r), m), em)
  +eim : Le(Rto.Out.top(im), Nat.max(1n+d, Rto.Out.top(r))) =
    (%Equal.sym(Nat, Rto.Out.top(im), Nat.max(1n+d, Rto.Out.top(g)), Rto.give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, 0n, False{}}), Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)));
     %Equal.sym(Nat, Rto.Out.top(g), Nat.max(1n+d, Rto.Out.top(r)), eg) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)));
     As.max.le(1n+d, Nat.max(1n+d, Rto.Out.top(r)), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), K.le.refl(Nat.max(1n+d, Rto.Out.top(r)))))
  +eih : Le(Rto.Out.top(ih), Nat.max(1n+d, Rto.Out.top(r))) =
    (%Equal.sym(Nat, Rto.Out.top(ih), Nat.max(1n+d, Rto.Out.top(ig)), Rto.give.top(Ma.Op.move{}, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, 0n, False{}}), Cd.Ref.any{}, d, ig)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)));
     %Equal.sym(Nat, Rto.Out.top(ig), Rto.Out.top(im), Rto.go.top(Cd.Out.count(g), im)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)));
     As.max.le(1n+d, Rto.Out.top(im), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), eim))
  %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(h), Nat.max(1n+d, Rto.Out.top(ist)), Rto.give.top(Ma.Op.count{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, ist)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
  %Equal.sym(Nat, Rto.Out.top(ist), Rto.Out.top(ih), Rto.steps.top(Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, Cd.Ref.local{d}, Cd.Wd.ref(Sl.Wd.of(Fl.Val.u32{1}))), Cd.Out.count(ih), Cd.Out.count(im), ih)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
  As.max.le(1n+d, Rto.Out.top(ih), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), eih)

def exp.half.put.w(+l: Nat, first: Bool, +d: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Exp.put(Sl.Exp.half(l, first), d, d, r)), 40n+Rln.Out.w(r)):
  match first:
    case True{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      Li.lin([Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n40()}, Li.Ex.v{4n}}, {==},
        (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
         (give.w.one(Ma.Op.left{}, Cd.Ref.local{l}, d, g),
          (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, d, r), {==})))))
    case False{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      Li.lin([Rln.Out.w(st), Rln.Out.w(h), Rln.Out.w(g), Rln.Out.w(m), Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{3n}}},
         Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{4n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n40()}, Li.Ex.v{4n}}, {==},
        (test.steps.w.le(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{}), Cd.Out.count(h), Cd.Out.count(m), h),
         (give.w.one(Ma.Op.right{}, Cd.Ref.local{l}, d, g),
          (Li.eq.le(Rln.Out.w(g), 4n+Rln.Out.w(m), Rln.go.m(1n, Cd.Out.count(r), m)),
           (give.w.one(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, d, r), {==})))))

def exp.half.put.top(+l: Nat, first: Bool, +d: Nat, +r: Cd.Out) ->
  Le(Rto.Out.top(Cd.Exp.put(Sl.Exp.half(l, first), d, d, r)), Nat.max(1n+d, Rto.Out.top(r))):
  match first:
    case True{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(h), Nat.max(1n+d, Rto.Out.top(g)), Rto.give.top(Ma.Op.left{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(g), Rto.Out.top(m), Rto.go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(m), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Ref.cell{l, 0n}, Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Rto.Out.top(r)), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), K.le.refl(Nat.max(1n+d, Rto.Out.top(r))))
    case False{}:
      +m = Cd.Give(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)
      +g = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Give(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)
      %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(Nt.Test.arr{}, Cd.Ref.local{l}, Cd.Wd.ref(Nt.Wd.none{})), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(h), Nat.max(1n+d, Rto.Out.top(g)), Rto.give.top(Ma.Op.right{}, Cd.Ref.local{l}, Cd.Ref.any{}, d, g)) : Le(_, Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(g), Rto.Out.top(m), Rto.go.top(Cd.Out.count(r), m)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
      %Equal.sym(Nat, Rto.Out.top(m), Nat.max(1n+d, Rto.Out.top(r)), Rto.give.top(Ma.Op.move{}, Cd.Ref.cell{l, 1n}, Cd.Ref.any{}, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Rto.Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Rto.Out.top(r)), Nat.max(1n+d, Rto.Out.top(r)), As.max.l(1n+d, Rto.Out.top(r)), K.le.refl(Nat.max(1n+d, Rto.Out.top(r))))

def Tree.w(t: Sl.Tree) -> Nat:
  match t:
    case Sl.Tree.none{}:
      0n
    case _:
      Nms.n100()

def seen.need.w(t: Sl.Tree, +l: Nat, +n: Nat, +r: Cd.Out) ->
  Le(Rln.Out.w(Cd.Exp.need(Sl.Exp.seen(t, Nt.Exp.loc{l}), True{}, n, r)), Nat.add(Tree.w(t), Rln.Out.w(r))):
  match t:
    case Sl.Tree.none{}:
      K.le.refl(Rln.Out.w(r))
    case Sl.Tree.leaf{}:
      exp.tree.put.w(l, n, r)
    case Sl.Tree.node{}:
      exp.tree.put.w(l, n, r)

def seen.need.top(t: Sl.Tree, +l: Nat, +n: Nat, +r: Cd.Out) ->
  Le(Rto.Out.top(Cd.Exp.need(Sl.Exp.seen(t, Nt.Exp.loc{l}), True{}, n, r)), Nat.max(1n+n, Rto.Out.top(r))):
  match t:
    case Sl.Tree.none{}:
      As.max.r(1n+n, Rto.Out.top(r))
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
  Le(Rln.Body.len(Cd.Fun.body(Sl.Fun.of(m, f, n, c))), Nat.add(Nms.n45(), Nat.add(Nat.mul(8n, n), Rln.Out.w(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}))))):
  match m:
    case 0n:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(o, f, n)), 1n+Rln.Out.w(o), Rln.out.body.len(o, f, n)) : Le(_, Nat.add(Nms.n45(), Nat.add(Nat.mul(8n, n), Rln.Out.w(o))))
      Li.lin([n, Rln.Out.w(o)], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})
    case 1n+(+p):
      +r0 = {Cd.Out{0, n, Nil{}} : Cd.Out}
      +oc = Cd.Ins.code(c, n, r0)
      +es = Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +oh = Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)
      +oo = Cd.Give(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)
      +elen : {List.length(&2, Nt.Exp, es) == Nat.add(n, 2n) : Nat} = exp.locs.len(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +hoh : Le(Rln.Out.w(oh), Nat.add(Nms.n20(), Nat.add(Nat.mul(8n, n), Rln.Out.w(oc)))) =
        Li.lin([Rln.Out.w(oh), n, Rln.Out.w(oc)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==},
          ((%elen : Le(Rln.Out.w(oh), Nat.add(4n, Nat.add(Nat.mul(8n, _), Rln.Out.w(oc))));
            jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc, exp.locs.simple(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], {==}))), {==}))
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(oo, f, n)), 1n+Rln.Out.w(oo), Rln.out.body.len(oo, f, n)) : Le(_, Nat.add(Nms.n45(), Nat.add(Nat.mul(8n, n), Rln.Out.w(oc))))
      Li.lin([Rln.Out.w(oo), Rln.Out.w(st), Rln.Out.w(oh), n, Rln.Out.w(oc)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==},
        (give.w.le(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st),
         (test.steps.w.le(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}, Cd.Out.count(oh), Cd.Out.count(oc), oh),
          (hoh, {==}))))

def fun.of.top(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  Le(Rto.Body.top(Cd.Fun.body(Sl.Fun.of(m, f, n, c))), Nat.max(2n+n, Rto.Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})))):
  match m:
    case 0n:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Rto.Body.top(Cd.Out.body(o, f, n)), Rto.Out.top(o), Rto.out.body.top(o, f, n)) : Le(_, Nat.max(2n+n, Rto.Out.top(o)))
      As.max.r(2n+n, Rto.Out.top(o))
    case 1n+(+p):
      +r0 = {Cd.Out{0, n, Nil{}} : Cd.Out}
      +oc = Cd.Ins.code(c, n, r0)
      +es = Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +oh = Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)
      +oo = Cd.Give(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)
      %Equal.sym(Nat, Rto.Body.top(Cd.Out.body(oo, f, n)), Rto.Out.top(oo), Rto.out.body.top(oo, f, n)) : Le(_, Nat.max(2n+n, Rto.Out.top(oc)))
      %Equal.sym(Nat, Rto.Out.top(oo), Nat.max(1n+n, Rto.Out.top(st)), Rto.give.top(Ma.Op.plus{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.hp()))}, Cd.Wd.ref(Nt.Wd.num{1n+p}), n, st)) : Le(_, Nat.max(2n+n, Rto.Out.top(oc)))
      %Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(oh), Rto.steps.top(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(oh), Cd.Out.count(oc), oh)) : Le(Nat.max(1n+n, _), Nat.max(2n+n, Rto.Out.top(oc)))
      As.max.le(1n+n, Rto.Out.top(oh), Nat.max(2n+n, Rto.Out.top(oc)),
        K.le.trans(1n+n, 2n+n, Nat.max(2n+n, Rto.Out.top(oc)), K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.l(2n+n, Rto.Out.top(oc))),
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, oc, exp.locs.simple(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], {==})))

# Section 3: Bwk.SymMatch, Bwk.EnvMatch, Flat/Select structural lemmas, code.self_top
# ---------------------------------------------------------------------------

def Blocks.w(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b))), Blocks.w(rest))

def Blocks.top0(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b))), Blocks.top0(rest))

def blocks.w.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>) ->
  {Blocks.w(List.append(&2, Fl.Block, as, bs)) == Nat.add(Blocks.w(as), Blocks.w(bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nat,
        Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(List.append(&2, Fl.Block, rest, bs))),
        Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Nat.add(Blocks.w(rest), Blocks.w(bs))),
        Nat.add(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest)), Blocks.w(bs)),
        Equal.cong(Nat, Nat, k => Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), k),
          Blocks.w(List.append(&2, Fl.Block, rest, bs)), Nat.add(Blocks.w(rest), Blocks.w(bs)), blocks.w.app(rest, bs)),
        Equal.sym(Nat, Nat.add(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest)), Blocks.w(bs)),
          Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Nat.add(Blocks.w(rest), Blocks.w(bs))),
          K.add.assoc(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(a))), Blocks.w(rest), Blocks.w(bs))))

def blocks.w.rev(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>) ->
  {Blocks.w(Fa.Blocks.rev(bs, r)) == Nat.add(Blocks.w(bs), Blocks.w(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +w = Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b)))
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

def mul16.max.le(+a: Nat, +b: Nat, +m: Nat, ha: Le(Nat.mul(Nms.n16(), a), m), hb: Le(Nat.mul(Nms.n16(), b), m)) ->
  Le(Nat.mul(Nms.n16(), Nat.max(a, b)), m):
  max.elim(k => Le(Nat.mul(Nms.n16(), k), m), a, b, ha, hb)

def env.snoc.simple(env: Sl.Env, +e: Nt.Exp, henv: {ExpsSimple(Env.es(env)) == True{} : Bool}, he: {Simple(e) == True{} : Bool}) ->
  {ExpsSimple(Env.es(Sl.Env.snoc(env, e))) == True{} : Bool}:
  match env henv:
    case Sl.Env{_, +es} h0:
      K.and.i(Simple(e), ExpsSimple(es), he, h0)

# Bwk.SymMatch and Bwk.EnvMatch
# ---------------------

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
  h: Le(w, Nat.add(Nat.mul(4n, la), Nat.add(Nat.add(Nat.mul(4n, lb), Nat.add(Nms.n43(), wgo)), wr)))) ->
  Le(w, Nat.add(Nat.mul(4n, Nat.add(Nms.n67(), Nat.add(la, lb))), Nat.add(wgo, wr))):
  Li.lin([w, la, lb, wgo, wr],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nms.n43()}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n67()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (h, {==}))

def lit.code.w.step(+q: Bk.Quan, +x: Fl.Atom, +y: Fl.Atom, +c0: Fl.Code, +se3: Sl.Env, +ke: Nt.Exp, +m3: Nat, +r: Cd.Out, +wgo: Nat,
  +hs3: {ExpsSimple(Env.es(se3)) == True{} : Bool},
  hnext: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)), Nat.add(wgo, Rln.Out.w(r)))) ->
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)), m3, r)), Nat.add(Nat.add(Nms.n43(), wgo), Rln.Out.w(r))):
  +next = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)
  +es = {[Sl.Atom.exp(se3, x), Sl.Atom.exp(se3, y)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se3, x)), Simple(Sl.Atom.exp(se3, y)) && True{}, atom.simple(se3, x, hs3), K.and.i(Simple(Sl.Atom.exp(se3, y)), True{}, atom.simple(se3, y, hs3), {==}))
  %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)),
    Nt.Ins.cell{Nt.Cell.pair{q}, es, Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3))},
    Bwk.gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3), Fl.Op.room(Fl.Op.tup{q, x, y}), d => Sl.Op.ins(Fl.Op.tup{q, x, y}, se3, m3, d))) :
    Le(Rln.Out.w(Cd.Ins.code(_, m3, r)), Nat.add(Nat.add(Nms.n43(), wgo), Rln.Out.w(r)))
  Li.lin([Rln.Out.w(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Rln.Out.w(next), wgo, Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n43()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==},
    (cell.put.w(Nt.Cell.pair{q}, es, m3, next, hes), (hnext, {==})))

def lit.code.w.go(num: Maybe<&2, Fl.Val>, +q: Bk.Quan, +a: Cd0.Val, +b: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Rln.Out.w(r))),
  hnone: (@+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
      {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
      Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Rln.Out.w(r)))) ->
    Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r)),
      Nat.add(Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), Nat.add(wgo, Rln.Out.w(r))))) ->
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.or(num, n, a0 => n0 => LitCont.app(k, a0, n0),
    go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), Nat.add(wgo, Rln.Out.w(r)))):
  match num:
    case Some{+val}:
      Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, Fl.Atom.imm{val}, n), senv, ke, m)), m, r)), Nat.mul(4n, By.Lit.cost(Cd0.Val.tup{q, a, b}, 1n, 2n)), wgo, Rln.Out.w(r)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (hgo(Fl.Atom.imm{val}, n, senv, m, hs), {==}))
    case None{}:
      hnone(hgo)

def lit.code.w(v: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, a, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Rln.Out.w(r)))) ->
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a0 => n0 => LitCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(4n, By.Lit.cost(v, 1n, 2n)), Nat.add(wgo, Rln.Out.w(r)))):
  match v:
    case Cd0.Val.lab{+j}:
      hgo(Fl.Atom.imm{Fl.Val.lab{j}}, n, senv, m, hs)
    case Cd0.Val.tup{+q, +a, +b}:
      lit.code.w.go(Fc.Lit.number(Cd0.Val.tup{q, a, b}), q, a, b, n, senv, ke, m, r, wgo, hs, k, hgo,
        hgo2 =>
          lit.code.w.tup.up(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r)),
            By.Lit.cost(a, 1n, 2n), By.Lit.cost(b, 1n, 2n), wgo, Rln.Out.w(r),
            lit.code.w(a, n, senv, ke, m, r, Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(Nms.n43(), wgo)), hs, LitCont.right{q, b, k},
              +x => +n2 => +se2 => +m2 => +hs2 =>
                (%Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(Nms.n43(), wgo)), Rln.Out.w(r)),
                   Nat.add(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(Nat.add(Nms.n43(), wgo), Rln.Out.w(r))),
                   K.add.assoc(Nat.mul(4n, By.Lit.cost(b, 1n, 2n)), Nat.add(Nms.n43(), wgo), Rln.Out.w(r))) :
                  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(b, n2, y => n3 => LitCont.app(LitCont.pair{q, x, k}, y, n3)), se2, ke, m2)), m2, r)), _);
                 lit.code.w(b, n2, se2, ke, m2, r, Nat.add(Nms.n43(), wgo), hs2, LitCont.pair{q, x, k},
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
  hn: Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), 1n+m3), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)), m3, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m3), Nat.add(Nms.n103(), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  +next = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3)), 1n+m3, r)
  +es = {[Sl.Atom.exp(se3, x), Sl.Atom.exp(se3, y)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se3, x)), Simple(Sl.Atom.exp(se3, y)) && True{}, atom.simple(se3, x, hs3), K.and.i(Simple(Sl.Atom.exp(se3, y)), True{}, atom.simple(se3, y, hs3), {==}))
  +M = Nat.max(Nat.add(Nat.mul(Nms.n16(), m3), Nat.add(Nms.n103(), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)))
  +hc : Le(Rto.Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(2n+m3, Rto.Out.top(next))) =
    K.le.trans(Rto.Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(Nat.max(1n+m3, 2n+m3), Rto.Out.top(next)), Nat.max(2n+m3, Rto.Out.top(next)),
      cell.put.top(Nt.Cell.pair{q}, es, m3, next, hes),
      max.mono(Nat.max(1n+m3, 2n+m3), 2n+m3, Rto.Out.top(next), Rto.Out.top(next), As.max.le(1n+m3, 2n+m3, 2n+m3, K.le.succ(1n+m3, 1n+m3, K.le.refl(1n+m3)), K.le.refl(2n+m3)), K.le.refl(Rto.Out.top(next))))
  %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, c0}, se3, ke, m3)),
    Nt.Ins.cell{Nt.Cell.pair{q}, es, Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3))},
    Bwk.gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), ke, 1n+m3), Fl.Op.room(Fl.Op.tup{q, x, y}), d => Sl.Op.ins(Fl.Op.tup{q, x, y}, se3, m3, d))) :
    Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, m3, r))), M)
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next))),
    Nat.mul(Nms.n16(), Nat.max(2n+m3, Rto.Out.top(next))), M,
    Li.lin([Rto.Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m3, next)), Nat.max(2n+m3, Rto.Out.top(next))],
      [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (hc, {==})),
    mul16.max.le(2n+m3, Rto.Out.top(next), M,
      K.le.trans(Nat.mul(Nms.n16(), 2n+m3), Nat.add(Nat.mul(Nms.n16(), m3), Nat.add(Nms.n103(), cgo)), M,
        Li.lin([m3, cgo], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nms.n103()}, Li.Ex.v{1n}}}, {==}, {==}),
        As.max.l(Nat.add(Nat.mul(Nms.n16(), m3), Nat.add(Nms.n103(), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(next)), Nat.max(Nat.add(Nat.mul(Nms.n16(), 1n+m3), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r))), M, hn,
        max.mono(Nat.add(Nat.mul(Nms.n16(), 1n+m3), cgo), Nat.add(Nat.mul(Nms.n16(), m3), Nat.add(Nms.n103(), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          Li.lin([m3, cgo], Nil{}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nms.n103()}, Li.Ex.v{1n}}}, {==}, {==}),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))))

def lit.code.top.go(num: Maybe<&2, Fl.Val>, +q: Bk.Quan, +a: Cd0.Val, +b: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r))),
      Nat.max(Nat.add(Nat.mul(Nms.n16(), m2), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
  hnone: (@+at: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
      {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
      Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, at, n2), se2, ke, m2)), m2, r))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m2), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
    Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r))),
      Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.or(num, n, a0 => n0 => LitCont.app(k, a0, n0),
    go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  match num:
    case Some{+val}:
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, Fl.Atom.imm{val}, n), senv, ke, m)), m, r))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r))),
        hgo(Fl.Atom.imm{val}, n, senv, m, hs),
        max.mono(Nat.add(Nat.mul(Nms.n16(), m), cgo), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)),
          Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          Li.lin([m, By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo], Nil{},
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.v{2n}},
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==}),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
    case None{}:
      hnone(hgo)

def lit.code.top(v: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: LitCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(LitCont.app(k, a, n2), se2, ke, m2)), m2, r))),
      Nat.max(Nat.add(Nat.mul(Nms.n16(), m2), cgo), Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a0 => n0 => LitCont.app(k, a0, n0)), senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(v, 5n, 5n), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  match v:
    case Cd0.Val.lab{+j}:
      hgo(Fl.Atom.imm{Fl.Val.lab{j}}, n, senv, m, hs)
    case Cd0.Val.tup{+q, +a, +b}:
      lit.code.top.go(Fc.Lit.number(Cd0.Val.tup{q, a, b}), q, a, b, n, senv, ke, m, r, cgo, hs, k, hgo,
        hgo2 =>
          K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(a, n, x => n2 => LitCont.app(LitCont.right{q, b, k}, x, n2)), senv, ke, m)), m, r))),
            Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(a, 5n, 5n), Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(Nms.n103(), cgo)))), Nat.mul(Nms.n16(), Rto.Out.top(r))),
            Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(Cd0.Val.tup{q, a, b}, 5n, 5n), cgo)), Nat.mul(Nms.n16(), Rto.Out.top(r))),
            lit.code.top(a, n, senv, ke, m, r, Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(Nms.n103(), cgo)), hs, LitCont.right{q, b, k},
              +x => +n2 => +se2 => +m2 => +hs2 =>
                lit.code.top(b, n2, se2, ke, m2, r, Nat.add(Nms.n103(), cgo), hs2, LitCont.pair{q, x, k},
                  +y => +n3 => +se3 => +m3 => +hs3 =>
                    lit.code.top.step(q, x, y, LitCont.app(k, Fl.Atom.loc{n3}, 1n+n3), se3, ke, m3, r, cgo, hs3,
                      hgo2(Fl.Atom.loc{n3}, 1n+n3, Sl.Env.snoc(se3, Nt.Exp.loc{m3}), 1n+m3, env.snoc.simple(se3, Nt.Exp.loc{m3}, hs3, {==}))))),
            max.mono(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(a, 5n, 5n), Nat.add(By.Lit.cost(b, 5n, 5n), Nat.add(Nms.n103(), cgo)))),
              Nat.add(Nat.mul(Nms.n16(), m), Nat.add(Nat.add(Nms.n103(), Nat.add(By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n))), cgo)),
              Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
              Li.lin([m, By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n), cgo], Nil{},
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nms.n103()}, Li.Ex.v{3n}}}}},
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n103()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, {==}, {==}),
              K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r))))))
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
  hnext: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)), Nat.add(wgo, Rln.Out.w(r)))) ->
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)), m2, r)), Nat.add(Nat.add(Nms.n31(), wgo), Rln.Out.w(r))):
  +next = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)
  +es = {[Sl.Atom.exp(se2, a), Sl.Atom.exp(se2, p)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se2, a)), Simple(Sl.Atom.exp(se2, p)) && True{}, atom.simple(se2, a, hs2), K.and.i(Simple(Sl.Atom.exp(se2, p)), True{}, atom.simple(se2, p, hs2), {==}))
  %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)),
    Nt.Ins.call{Sl.Rt.cons(), es, Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2))},
    Bwk.gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2), Fl.Op.room(Fl.Op.con{a, p}), d => Sl.Op.ins(Fl.Op.con{a, p}, se2, m2, d))) :
    Le(Rln.Out.w(Cd.Ins.code(_, m2, r)), Nat.add(Nat.add(Nms.n31(), wgo), Rln.Out.w(r)))
  Li.lin([Rln.Out.w(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next)), Rln.Out.w(next), wgo, Rln.Out.w(r)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n31()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==},
    (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next, hes), (hnext, {==})))

def le.add.mul31(+w: Nat, +l: Nat, +wgo: Nat, +wr: Nat,
  h: Le(w, Nat.add(Nat.mul(Nms.n31(), l), Nat.add(Nat.add(Nms.n31(), wgo), wr)))) ->
  Le(w, Nat.add(Nat.mul(Nms.n31(), 1n+l), Nat.add(wgo, wr))):
  Li.lin([w, l, wgo, wr],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n31(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n31()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (h, {==}))

def atoms.list.w(as: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +wgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: ListCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(ListCont.app(k, a, n2), se2, ke, m2)), m2, r)), Nat.add(wgo, Rln.Out.w(r)))) ->
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, a0 => n0 => ListCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.add(Nat.mul(Nms.n31(), List.length(&2, Fl.Atom, as)), Nat.add(wgo, Rln.Out.w(r)))):
  match as:
    case Nil{}:
      hgo(Fl.Atom.imm{Fl.Val.nil{}}, n, senv, m, hs)
    case Con{+a, +rest}:
      le.add.mul31(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Atoms.list(rest, n, p => n2 => ListCont.app(ListCont.con{a, k}, p, n2)), senv, ke, m)), m, r)),
        List.length(&2, Fl.Atom, rest), wgo, Rln.Out.w(r),
        atoms.list.w(rest, n, senv, ke, m, r, Nat.add(Nms.n31(), wgo), hs, ListCont.con{a, k},
          +p => +n2 => +se2 => +m2 => +hs2 =>
            atoms.list.w.step(a, p, ListCont.app(k, Fl.Atom.loc{n2}, 1n+n2), se2, ke, m2, r, wgo, hs2,
              hgo(Fl.Atom.loc{n2}, 1n+n2, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), 1n+m2, env.snoc.simple(se2, Nt.Exp.loc{m2}, hs2, {==})))))

def atoms.list.top.step(+a: Fl.Atom, +p: Fl.Atom, +c0: Fl.Code, +se2: Sl.Env, +ke: Nt.Exp, +m2: Nat, +r: Cd.Out, +tgo: Nat,
  +hs2: {ExpsSimple(Env.es(se2)) == True{} : Bool},
  hnext: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)),
    Nat.max(Nat.add(tgo, 1n+m2), Rto.Out.top(r)))) ->
  Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)), m2, r)),
    Nat.max(Nat.add(1n+Nat.max(2n, tgo), m2), Rto.Out.top(r))):
  +next = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2)), 1n+m2, r)
  +es = {[Sl.Atom.exp(se2, a), Sl.Atom.exp(se2, p)] : List<&2, Nt.Exp>}
  +hes = K.and.i(Simple(Sl.Atom.exp(se2, a)), Simple(Sl.Atom.exp(se2, p)) && True{}, atom.simple(se2, a, hs2), K.and.i(Simple(Sl.Atom.exp(se2, p)), True{}, atom.simple(se2, p, hs2), {==}))
  +M = Nat.max(Nat.add(1n+Nat.max(2n, tgo), m2), Rto.Out.top(r))
  %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, c0}, se2, ke, m2)),
    Nt.Ins.call{Sl.Rt.cons(), es, Bwk.Gen.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2))},
    Bwk.gen.with.c(Sl.Code.gen(c0, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), ke, 1n+m2), Fl.Op.room(Fl.Op.con{a, p}), d => Sl.Op.ins(Fl.Op.con{a, p}, se2, m2, d))) :
    Le(Rto.Out.top(Cd.Ins.code(_, m2, r)), M)
  K.le.trans(Rto.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next)),
    Nat.max(Nat.max(1n+m2, 1n+m2), Rto.Out.top(next)), M,
    call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m2, 0n, m2, next, hes),
    As.max.le(Nat.max(1n+m2, 1n+m2), Rto.Out.top(next), M,
      K.le.trans(Nat.max(1n+m2, 1n+m2), Nat.add(1n+Nat.max(2n, tgo), m2), M,
        As.max.le(1n+m2, 1n+m2, Nat.add(1n+Nat.max(2n, tgo), m2),
          Li.lin([Nat.max(2n, tgo), m2], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==}),
          Li.lin([Nat.max(2n, tgo), m2], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})),
        As.max.l(Nat.add(1n+Nat.max(2n, tgo), m2), Rto.Out.top(r))),
      K.le.trans(Rto.Out.top(next), Nat.max(Nat.add(tgo, 1n+m2), Rto.Out.top(r)), M, hnext,
        max.mono(Nat.add(tgo, 1n+m2), Nat.add(1n+Nat.max(2n, tgo), m2), Rto.Out.top(r), Rto.Out.top(r),
          Li.lin([tgo, Nat.max(2n, tgo), m2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (As.max.r(2n, tgo), {==})),
          K.le.refl(Rto.Out.top(r))))))

def atoms.list.top(as: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +tgo: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +k: ListCont,
  hgo: @+a: Fl.Atom -> @+n2: Nat -> @+se2: Sl.Env -> @+m2: Nat ->
    {ExpsSimple(Env.es(se2)) == True{} : Bool} ->
    Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(ListCont.app(k, a, n2), se2, ke, m2)), m2, r)),
      Nat.max(Nat.add(tgo, m2), Rto.Out.top(r)))) ->
  Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, a0 => n0 => ListCont.app(k, a0, n0)), senv, ke, m)), m, r)),
    Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, as), Nat.max(2n, tgo)), m), Rto.Out.top(r))):
  match as:
    case Nil{}:
      K.le.trans(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(ListCont.app(k, Fl.Atom.imm{Fl.Val.nil{}}, n), senv, ke, m)), m, r)),
        Nat.max(Nat.add(tgo, m), Rto.Out.top(r)),
        Nat.max(Nat.add(Nat.max(2n, tgo), m), Rto.Out.top(r)),
        hgo(Fl.Atom.imm{Fl.Val.nil{}}, n, senv, m, hs),
        max.mono(Nat.add(tgo, m), Nat.add(Nat.max(2n, tgo), m), Rto.Out.top(r), Rto.Out.top(r),
          Li.lin([tgo, Nat.max(2n, tgo), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (As.max.r(2n, tgo), {==})),
          K.le.refl(Rto.Out.top(r))))
    case Con{+a, +rest}:
      +hm : Le(Nat.max(2n, 1n+Nat.max(2n, tgo)), 1n+Nat.max(2n, tgo)) =
        As.max.le(2n, 1n+Nat.max(2n, tgo), 1n+Nat.max(2n, tgo),
          K.le.succ(2n, Nat.max(2n, tgo), As.max.l(2n, tgo)), K.le.refl(1n+Nat.max(2n, tgo)))
      K.le.trans(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Atoms.list(rest, n, p => n2 => ListCont.app(ListCont.con{a, k}, p, n2)), senv, ke, m)), m, r)),
        Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo))), m), Rto.Out.top(r)),
        Nat.max(Nat.add(Nat.add(1n+List.length(&2, Fl.Atom, rest), Nat.max(2n, tgo)), m), Rto.Out.top(r)),
        atoms.list.top(rest, n, senv, ke, m, r, 1n+Nat.max(2n, tgo), hs, ListCont.con{a, k},
          +p => +n2 => +se2 => +m2 => +hs2 =>
            atoms.list.top.step(a, p, ListCont.app(k, Fl.Atom.loc{n2}, 1n+n2), se2, ke, m2, r, tgo, hs2,
              hgo(Fl.Atom.loc{n2}, 1n+n2, Sl.Env.snoc(se2, Nt.Exp.loc{m2}), 1n+m2, env.snoc.simple(se2, Nt.Exp.loc{m2}, hs2, {==})))),
        max.mono(Nat.add(Nat.add(List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo))), m),
          Nat.add(Nat.add(1n+List.length(&2, Fl.Atom, rest), Nat.max(2n, tgo)), m), Rto.Out.top(r), Rto.Out.top(r),
          Li.lin([List.length(&2, Fl.Atom, rest), Nat.max(2n, 1n+Nat.max(2n, tgo)), Nat.max(2n, tgo), m],
            [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
            Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}},
            Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hm, {==})),
          K.le.refl(Rto.Out.top(r))))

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

def lets.cost.r1(n: Nat) -> Le(Nat.mul(Nms.n36(), n), Nat.mul(4n, By.Lets.cost(n, 1n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([p, By.Lets.cost(p, 1n)], [Li.Hy{1n, Li.Ex.mul{Nms.n36(), Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}],
        Li.Ex.mul{Nms.n36(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n55()}, Li.Ex.v{1n}}}, {==}, (lets.cost.r1(p), {==}))

def lets.cost.r5(n: Nat) -> Le(Nat.mul(Nms.n16(), n), By.Lets.cost(n, 5n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([p, By.Lets.cost(p, 5n)], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{Nms.n79()}, Li.Ex.v{1n}}, {==}, (lets.cost.r5(p), {==}))

def tree.w.le(t: Sl.Tree) -> Le(Nat.mul(2n, Tree.w(t)), By.Tree.cost(t)):
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

def tree.or.cost(t: Sl.Tree, +u: Sl.Tree, hu: Le(Nms.n1000(), By.Tree.cost(u))) -> Le(Nms.n1000(), By.Tree.cost(Sl.Tree.or(t, u))):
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

def tree.of.leaf.go(b: Bool, +j: List<&2, Word(8n)>, eb: {Sd.Name.same(j, Sl.Name.leaf()) == b : Bool}, h: {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.leaf{} : Sl.Tree}) ->
  Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))):
  match b eb h:
    case True{} eb0 _:
      %Equal.sym(Bool, Sd.Name.same(j, Sl.Name.leaf()), True{}, eb0) : Le(Nms.n1000(), By.Tree.cost(Sl.Tree.or(Sl.Tree.if(_, Sl.Tree.leaf{}), Sl.Tree.if(Sd.Name.same(j, Sl.Name.node()), Sl.Tree.node{}))))
      {==}
    case False{} _ h0:
      K.ff(Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.leaf.two(b: Bool, +j: List<&2, Word(8n)>, h: {Sl.Tree.if(b, Sl.Tree.node{}) == Sl.Tree.leaf{} : Sl.Tree}) ->
  K.P2({2n == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))):
  match b h:
    case True{} h0:
      K.ff(K.P2({2n == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.node{}, Sl.Tree.leaf{}, h0))
    case False{} h0:
      K.ff(K.P2({2n == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.leaf(+j: List<&2, Word(8n)>, r: Nat, h: {Sl.Tree.of(j, r) == Sl.Tree.leaf{} : Sl.Tree}) ->
  K.P2({r == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))):
  match r h:
    case 1n h0:
      ({==}, tree.of.leaf.go(Sd.Name.same(j, Sl.Name.leaf()), j, {==}, h0))
    case 0n h0:
      K.ff(K.P2({0n == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))),
        Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))
    case 2n h0:
      tree.of.leaf.two(Sd.Name.same(j, Sl.Name.node()), j, h0)
    case 3n+(+p) h0:
      K.ff(K.P2({3n+p == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))),
        Equal.cong(Sl.Tree, Bool, Tree.is_leaf, Sl.Tree.none{}, Sl.Tree.leaf{}, h0))

def tree.of.node.go(b: Bool, +j: List<&2, Word(8n)>, eb: {Sd.Name.same(j, Sl.Name.node()) == b : Bool}, h: {Sl.Tree.if(b, Sl.Tree.node{}) == Sl.Tree.node{} : Sl.Tree}) ->
  Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))):
  match b eb h:
    case True{} eb0 _:
      %Equal.sym(Bool, Sd.Name.same(j, Sl.Name.node()), True{}, eb0) : Le(Nms.n1000(), By.Tree.cost(Sl.Tree.or(Sl.Tree.if(Sd.Name.same(j, Sl.Name.leaf()), Sl.Tree.leaf{}), Sl.Tree.if(_, Sl.Tree.node{}))))
      tree.or.cost(Sl.Tree.if(Sd.Name.same(j, Sl.Name.leaf()), Sl.Tree.leaf{}), Sl.Tree.node{}, {==})
    case False{} _ h0:
      K.ff(Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

def tree.of.node.one(b: Bool, +j: List<&2, Word(8n)>, h: {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.node{} : Sl.Tree}) ->
  K.P2({1n == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))):
  match b h:
    case True{} h0:
      K.ff(K.P2({1n == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.leaf{}, Sl.Tree.node{}, h0))
    case False{} h0:
      K.ff(K.P2({1n == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

def tree.of.node(+j: List<&2, Word(8n)>, r: Nat, h: {Sl.Tree.of(j, r) == Sl.Tree.node{} : Sl.Tree}) ->
  K.P2({r == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))):
  match r h:
    case 2n h0:
      ({==}, tree.of.node.go(Sd.Name.same(j, Sl.Name.node()), j, {==}, h0))
    case 0n h0:
      K.ff(K.P2({0n == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))
    case 1n h0:
      tree.of.node.one(Sd.Name.same(j, Sl.Name.leaf()), j, h0)
    case 3n+(+p) h0:
      K.ff(K.P2({3n+p == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j)))), Equal.cong(Sl.Tree, Bool, Tree.is_node, Sl.Tree.none{}, Sl.Tree.node{}, h0))

# Section 3: Unified Mode (SelfTopBound & BothBound) for Code.flat
# ----------------------------------------------------------------

def SelfTopBound(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat) -> Data:
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))))

def BothBound(rf: Fa.Flat, senv: Sl.Env, ke: Nt.Exp, m: Nat, r: Cd.Out, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  K.P2(
    Le(Nat.add(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Bwk.Flat.bs(rf))),
       Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs)))),
    Le(Nat.mul(Nms.n16(), Blocks.top0(Bwk.Flat.bs(rf))),
       Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))

def both.w(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, cost)) ->
  Le(Nat.add(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Bwk.Flat.bs(rf))),
     Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs)))):
  (hw, _) = h
  hw

def both.top(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, cost)) ->
  Le(Nat.mul(Nms.n16(), Blocks.top0(Bwk.Flat.bs(rf))),
     Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))):
  (_, ht) = h
  ht

def BlockBound(fn: Nt.Fn, w: Fl.Way, nb: Nat, rf: Fa.Flat, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  K.P2(
    Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(rf)}))), Blocks.w(Bwk.Flat.bs(rf))),
       Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
    Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(rf)}))), Blocks.top0(Bwk.Flat.bs(rf)))),
       Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))

type Mode is Data:
  Mode.top{}
  Mode.both{}

def Mode.r(md: Mode) -> Nat:
  match md:
    case Mode.top{}: 5n
    case Mode.both{}: 1n

def Mode.o(md: Mode) -> Nat:
  match md:
    case Mode.top{}: 5n
    case Mode.both{}: 2n

def Mode.pick(md: Mode, a: Nat, b: Nat) -> Nat:
  match md:
    case Mode.top{}: a
    case Mode.both{}: b

def Mode.Bound(md: Mode, rf: Fa.Flat, senv: Sl.Env, ke: Nt.Exp, m: Nat, r: Cd.Out, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  match md:
    case Mode.top{}: SelfTopBound(Bwk.Flat.c(rf), senv, ke, m, r, cost)
    case Mode.both{}: BothBound(rf, senv, ke, m, r, bs, cost)

def Mode.Block(md: Mode, fn: Nt.Fn, w: Fl.Way, nb: Nat, rf: Fa.Flat, bs: List<&2, Fl.Block>, cost: Nat) -> Data:
  match md:
    case Mode.top{}: Unit
    case Mode.both{}: BlockBound(fn, w, nb, rf, bs, cost)

def mode.r.ge1(md: Mode) -> Le(1n, Mode.r(md)):
  match md:
    case Mode.top{}: {==}
    case Mode.both{}: {==}

def mode.r1.ge2(md: Mode) -> Le(2n, 1n+Mode.r(md)):
  match md:
    case Mode.top{}: {==}
    case Mode.both{}: {==}

def mode.open.base(md: Mode) -> {Nat.add(12n, Nat.mul(4n, Mode.r(md))) == Mode.pick(md, Nms.n32(), Nms.n16()) : Nat}:
  match md:
    case Mode.top{}: {==}
    case Mode.both{}: {==}

def mode.call.hc(md: Mode, +as: List<&2, Cd0.Atom>, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hk: Le(2n, k), hag: Le(Nat.mul(Nat.add(9n, Nat.mul(3n, Mode.r(md))), List.length(&2, Cd0.Atom, as)), By.Args.cost(as, kn, Mode.r(md)))) ->
  Le(Nat.add(Mode.pick(md, 0n, Nms.n20()), Nat.mul(Mode.pick(md, Nms.n16(), Nms.n31()), List.length(&2, Cd0.Atom, as))),
     Nat.mul(Mode.pick(md, 1n, 4n), Nat.add(13n, Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(k, By.Args.cost(as, kn, Mode.r(md))))))):
  match md hag:
    case Mode.top{} hag0:
      Li.lin([List.length(&2, Cd0.Atom, as), By.Args.cost(as, kn, 5n), By.Late(late, 5n, 5n), k], [Li.Hy{1n, Li.Ex.mul{Nms.n24(), Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}, Li.Ex.k{0n}}, {==}, (hag0, {==}))
    case Mode.both{} hag0:
      Li.lin([List.length(&2, Cd0.Atom, as), By.Args.cost(as, kn, 1n), By.Late(late, 1n, 2n), k],
        [Li.Hy{4n, Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n31(), Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, {==}, (hag0, (hk, {==})))

def mode.pap.ge(md: Mode, +a: Cd0.Atom, +kn: List<&2, By.Know>, +csub: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n57(), Nms.n35()), csub), Nat.add(Nat.add(Nms.n27(), Nat.add(Nat.mul(4n, Mode.r(md)), Nat.mul(2n, Mode.o(md)))), Nat.add(By.Atom.price(a, kn, Mode.r(md)), csub))):
  match md:
    case Mode.top{}: Li.lin([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n57()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n57()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})
    case Mode.both{}: Li.lin([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n35()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n35()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})

def mode.tup.ge(md: Mode, +a: Cd0.Atom, +b: Cd0.Atom, +kn: List<&2, By.Know>, +csub: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n87(), Nms.n51()), csub), Nat.add(Nat.add(Nms.n37(), Nat.add(Nat.mul(6n, Mode.r(md)), Nat.mul(4n, Mode.o(md)))), Nat.add(By.Atom.price(a, kn, Mode.r(md)), Nat.add(By.Atom.price(b, kn, Mode.r(md)), csub)))):
  match md:
    case Mode.top{}: Li.lin([By.Atom.price(a, kn, 5n), By.Atom.price(b, kn, 5n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n87()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nms.n87()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})
    case Mode.both{}: Li.lin([By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==})

def mode.con.ge(md: Mode, +a: Cd0.Atom, +b: Cd0.Atom, +kn: List<&2, By.Know>, +late: Bool, +csub: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n16(), 8n), csub), Nat.add(Nat.add(6n, Nat.mul(2n, Mode.r(md))), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(By.Atom.price(a, kn, Mode.r(md)), Nat.add(By.Atom.price(b, kn, Mode.r(md)), csub))))):
  match md:
    case Mode.top{}: Li.lin([By.Late(late, 5n, 5n), By.Atom.price(a, kn, 5n), By.Atom.price(b, kn, 5n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, {==})
    case Mode.both{}: Li.lin([By.Late(late, 1n, 2n), By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), csub], Nil{}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, {==})

def mode.split.ge(md: Mode, +a: Cd0.Atom, +kn: List<&2, By.Know>, +csub: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n71(), Nms.n51()), csub), Nat.add(Nat.add(Nms.n46(), Nat.mul(5n, Mode.r(md))), Nat.add(Nat.mul(3n, By.Atom.price(a, kn, Mode.r(md))), csub))):
  match md:
    case Mode.top{}: Li.lin([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n71()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n71()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})
    case Mode.both{}: Li.lin([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})

def mode.unpair.ge(md: Mode, +a: Cd0.Atom, +kn: List<&2, By.Know>, +csub: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n88(), Nms.n64()), csub), Nat.add(Nat.add(Nms.n58(), Nat.mul(6n, Mode.r(md))), Nat.add(Nat.mul(3n, By.Atom.price(a, kn, Mode.r(md))), csub))):
  match md:
    case Mode.top{}: Li.lin([By.Atom.price(a, kn, 5n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n88()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n88()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})
    case Mode.both{}: Li.lin([By.Atom.price(a, kn, 1n), csub], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n64()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n64()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==})

def mode.case.ge(md: Mode, +a: Cd0.Atom, +j: List<&2, Word(8n)>, +nr: Nat, +kn: List<&2, By.Know>, +ch: Nat, +cm: Nat) ->
  Le(Nat.add(Mode.pick(md, Nms.n146(), Nms.n106()), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(ch, cm))),
     Nat.add(Nat.add(Nms.n96(), Nat.mul(10n, Mode.r(md))), Nat.add(Nat.mul(3n, By.Atom.price(a, kn, Mode.r(md))), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(ch, cm))))):
  match md:
    case Mode.top{}:
      Li.lin([By.Atom.price(a, kn, 5n), By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch, cm], Nil{},
        Li.Ex.add{Li.Ex.k{Nms.n146()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}},
        Li.Ex.add{Li.Ex.k{Nms.n146()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, {==}, {==})
    case Mode.both{}:
      Li.lin([By.Atom.price(a, kn, 1n), By.Fields.cost(Nt.Special.of(j), nr, 1n), By.Tree.cost(Sl.Tree.named(j)), ch, cm], Nil{},
        Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}},
        Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, {==}, {==})

# Core SelfTopBound & BothBound primitives
# ----------------------------------------

def self.top.up(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +c1: Nat, +c2: Nat,
  h: SelfTopBound(fc, senv, ke, m, r, c1), hle: Le(c1, c2)) ->
  SelfTopBound(fc, senv, ke, m, r, c2):
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(c1, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))),
    Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(c2, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))),
    h,
    max.mono(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(c1, Nms.n64())), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(c2, Nms.n64())),
      Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
      Li.lin([m, c1, c2], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}},
        Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hle, {==})),
      K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))

def self.top.stuck(+senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat) ->
  SelfTopBound(Fl.Code.stuck{}, senv, ke, m, r, cost):
  %Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Rto.Out.top(r), ins.stuck.top(m, r)) :
    Le(Nat.mul(Nms.n16(), _), Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))))
  As.max.r(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))

def self.top.leaf(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +d: Nat, +cost: Nat,
  ho: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Rto.Out.top(r))),
  hd: Le(Nat.mul(Nms.n16(), d), Nat.add(cost, Nms.n64()))) ->
  SelfTopBound(fc, senv, ke, m, r, cost):
  +M = Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.mul(Nms.n16(), Nat.max(Nat.add(d, m), Rto.Out.top(r))), M,
    Li.lin([Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Rto.Out.top(r))],
      [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (ho, {==})),
    mul16.max.le(Nat.add(d, m), Rto.Out.top(r), M,
      K.le.trans(Nat.mul(Nms.n16(), Nat.add(d, m)), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), M,
        Li.lin([d, m, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}],
          Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hd, {==})),
        As.max.l(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
      As.max.r(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))))

def self.top.step(+fc: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +d: Nat, +dm: Nat, +sub_top: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), sub_top)),
  h2: Le(Nat.mul(Nms.n16(), sub_top), Nat.max(Nat.add(Nat.mul(Nms.n16(), Nat.add(dm, m)), Nat.add(csub, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
  hd: Le(Nat.mul(Nms.n16(), d), Nat.add(cost, Nms.n64())),
  hdm: Le(Nat.add(Nat.mul(Nms.n16(), dm), csub), cost)) ->
  SelfTopBound(fc, senv, ke, m, r, cost):
  +M = Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r))),
    Nat.mul(Nms.n16(), Nat.max(Nat.add(d, m), sub_top)), M,
    Li.lin([Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(fc, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), sub_top)],
      [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (h1, {==})),
    mul16.max.le(Nat.add(d, m), sub_top, M,
      K.le.trans(Nat.mul(Nms.n16(), Nat.add(d, m)), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), M,
        Li.lin([d, m, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}],
          Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hd, {==})),
        As.max.l(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
      K.le.trans(Nat.mul(Nms.n16(), sub_top), Nat.max(Nat.add(Nat.mul(Nms.n16(), Nat.add(dm, m)), Nat.add(csub, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))), M, h2,
        max.mono(Nat.add(Nat.mul(Nms.n16(), Nat.add(dm, m)), Nat.add(csub, Nms.n64())), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())),
          Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          Li.lin([dm, m, csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}},
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nms.n64()}}}, {==}, (hdm, {==})),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))))

def both.up(+rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat,
  h: BothBound(rf, senv, ke, m, r, bs, c1), +hle: Le(c1, c2)) ->
  BothBound(rf, senv, ke, m, r, bs, c2):
  (hw, ht) = h
  (Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, m)), m, r)), Blocks.w(Bwk.Flat.bs(rf)), c1, c2, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}},
      Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, {==}, (hw, (hle, {==}))),
   K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(Bwk.Flat.bs(rf))), Nat.max(Nat.add(c1, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(c2, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), ht,
     max.mono(Nat.add(c1, Nms.n5256()), Nat.add(c2, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
       Li.lin([c1, c2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hle, {==})),
       K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs))))))

def both.leaf(+c: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  hw: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(Nat.mul(4n, cost), Rln.Out.w(r)))) ->
  BothBound(Fa.Flat{c, bs, u}, senv, ke, m, r, bs, cost):
  (Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Blocks.w(bs), cost, Rln.Out.w(r)],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, {==}, (hw, {==})),
   As.max.r(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))))

def both.stuck(+senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  hc: Le(2n, cost)) -> BothBound(Fa.Flat.stuck(bs, u), senv, ke, m, r, bs, cost):
  both.leaf(Fl.Code.stuck{}, senv, ke, m, r, bs, u, cost,
    Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), cost, Rln.Out.w(r)],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{1n}}],
      Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (ins.stuck.w(m, r), (hc, {==}))))

def both.step(+c: Fl.Code, +c0: Fl.Code, +senv: Sl.Env, +se2: Sl.Env, +ke: Nt.Exp, +m: Nat, +m2: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +addw: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, m2)), m2, r)))),
  hsub: BothBound(Fa.Flat{c0, bs2, u2}, se2, ke, m2, r, bs, csub),
  hcw: Le(Nat.add(addw, Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hct: Le(csub, cost)) ->
  BothBound(Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  (hw, ht) = hsub
  (Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, m2)), m2, r)), Blocks.w(bs2), addw, csub, cost, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, {==}, (h1, (hw, (hcw, {==})))),
   K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(csub, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), ht,
     max.mono(Nat.add(csub, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
       Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hct, {==})),
       K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs))))))

def both.stuck.from(+se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +csub: Nat, +cost: Nat,
  hsub: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, bs, csub), hct: Le(csub, cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  both.up(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, csub, cost, hsub, hct)

def both.or.top(+bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  ht1: Le(Nat.mul(Nms.n16(), Blocks.top0(bs1)), Nat.max(Nat.add(ch, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
  ht2: Le(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(cm, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs1)))),
  hch: Le(ch, cost), hcm: Le(cm, cost)) ->
  Le(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))):
  K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(cm, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs1))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), ht2,
    As.max.le(Nat.add(cm, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs1)), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
      K.le.trans(Nat.add(cm, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
        Li.lin([cm, cost], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hcm, {==})),
        As.max.l(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
      K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs1)), Nat.max(Nat.add(ch, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), ht1,
        max.mono(Nat.add(ch, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
          Li.lin([ch, cost], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hch, {==})),
          K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs)))))))

def both.chain.top(+blk: Fl.Block, +bs0: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  hbt: Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
  hrt: Le(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(csub, Nms.n5256()), Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))))),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  Le(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))):
  both.or.top(bs, Con{blk, bs0}, bs2, bf, csub, cost, hbt, hrt, hbf, hcs)

def both.chain.stuck(+blk: Fl.Block, +bs0: List<&2, Fl.Block>, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +bf: Nat, +csub: Nat, +cost: Nat,
  hbw: Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
  hsub: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, Con{blk, bs0}, csub),
  hcw: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  (hrw, hrt) = hsub
  (Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs2), Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0), bf, csub, cost, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{8n}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, {==}, (hrw, (hbw, (hcw, {==})))),
   both.chain.top(blk, bs0, bs, bs2, bf, csub, cost, hbt, hrt, hbf, hcs))

def both.chain.step(+c: Fl.Code, +c0: Fl.Code, +blk: Fl.Block, +bs0: List<&2, Fl.Block>, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +addw: Nat, +bf: Nat, +csub: Nat, +cost: Nat,
  h1: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke2, m2)), m2, r)))),
  hbw: Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
  hsub: BothBound(Fa.Flat{c0, bs2, u2}, se2, ke2, m2, r, Con{blk, bs0}, csub),
  hcw: Le(Nat.add(addw, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  BothBound(Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  (hrw, hrt) = hsub
  (Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke2, m2)), m2, r)),
           Blocks.w(bs2), Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0), addw, bf, csub, cost, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.v{10n}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.mul{4n, Li.Ex.v{7n}}}}, Li.Ex.mul{4n, Li.Ex.v{8n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}, {==}, (h1, (hrw, (hbw, (hcw, {==}))))),
   both.chain.top(blk, bs0, bs, bs2, bf, csub, cost, hbt, hrt, hbf, hcs))

def both.hold.nil(+rf: Fa.Flat, +blk: Fl.Block, +bs0: List<&2, Fl.Block>,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +c0: Nat, +cost0: Nat,
  hbw: Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0)), Nat.add(Nat.mul(4n, bf), Blocks.w(bs))),
  hbt: Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.top0(bs0))), Nat.max(Nat.add(bf, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
  hr0: BothBound(rf, senv, ke, m, r, Con{blk, bs0}, c0),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0)) ->
  BothBound(rf, senv, ke, m, r, bs, cost0):
  (hrw, hrt) = hr0
  (Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, m)), m, r)),
           Blocks.w(Bwk.Flat.bs(rf)), Rln.Body.len(Cd.Fun.body(Sl.Block.fun(blk))), Blocks.w(bs0),
           bf, c0, cost0, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{8n}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, {==}, (hrw, (hbw, (hcw0, {==})))),
   both.chain.top(blk, bs0, bs, Bwk.Flat.bs(rf), bf, c0, cost0, hbt, hrt, hbf0, hc00))

def flat.or.both.stuck(+se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat, +ch: Nat, +cm: Nat, +cost: Nat,
  h1: BothBound(Fa.Flat{Fl.Code.stuck{}, bs1, u1}, se1, ke, m1, Cd.Out{0, m1, Nil{}}, bs, ch),
  h2: BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke, m2, r, bs1, cm),
  +hsum: Le(Nat.add(ch, cm), cost)) ->
  BothBound(Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  (hw1, ht1) = h1
  (hw2, ht2) = h2
  +hch : Le(ch, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  (Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs2), Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m1, Cd.Out{0, m1, Nil{}})), Blocks.w(bs1), ch, cm, cost, Rln.Out.w(r), Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{8n}}}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}}},
      Li.Hy{4n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, {==}, (hw1, (hw2, (hsum, {==})))),
   both.or.top(bs, bs1, bs2, ch, cm, cost, ht1, ht2, hch, hcm))

# Unified Mode combinators
# ------------------------

def mode.up(md: Mode, +rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat,
  h: Mode.Bound(md, rf, senv, ke, m, r, bs, c1), hle: Le(c1, c2)) ->
  Mode.Bound(md, rf, senv, ke, m, r, bs, c2):
  match md h:
    case Mode.top{} h0: self.top.up(Bwk.Flat.c(rf), senv, ke, m, r, c1, c2, h0, hle)
    case Mode.both{} h0: both.up(rf, senv, ke, m, r, bs, c1, c2, h0, hle)

def mode.stuck(md: Mode, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  hc2: Le(2n, cost)) -> Mode.Bound(md, Fa.Flat.stuck(bs, u), senv, ke, m, r, bs, cost):
  match md:
    case Mode.top{}: self.top.stuck(senv, ke, m, r, cost)
    case Mode.both{}: both.stuck(senv, ke, m, r, bs, u, cost, hc2)

def mode.stuck.from(md: Mode, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat, +csub: Nat, +cost: Nat,
  hsub: Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, bs, csub), hct: Le(csub, cost)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md hsub:
    case Mode.top{} _: self.top.stuck(senv, ke, m, r, cost)
    case Mode.both{} h0: both.stuck.from(se2, ke2, m2, senv, ke, m, r, bs, bs2, u2, csub, cost, h0, hct)

def mode.apart(md: Mode, x: Fl.Atom, +bs: List<&2, Fl.Block>, +u: Nat, body: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +cost: Nat, hc2: Le(2n, cost),
  hloc: @+i: Nat -> {x == Fl.Atom.loc{i} : Fl.Atom} -> Mode.Bound(md, body(Unit{}), senv, ke, m, r, bs, cost)) ->
  Mode.Bound(md, Fa.Flat.apart(x, bs, u, body), senv, ke, m, r, bs, cost):
  match x hloc:
    case Fl.Atom.loc{+i} hl: hl(i, {==})
    case Fl.Atom.imm{_} _: mode.stuck(md, senv, ke, m, r, bs, u, cost, hc2)

def mode.if2(md: Mode, ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat,
  h1: Mode.Bound(md, r1(Unit{}), senv, ke, m, r, bs, c1),
  h2: Mode.Bound(md, r2(Unit{}), senv, ke, m, r, bs, c2)) ->
  Mode.Bound(md, Fa.Flat.if(ok, r1, r2), senv, ke, m, r, bs, Nat.max(c1, c2)):
  match ok:
    case True{}: mode.up(md, r1(Unit{}), senv, ke, m, r, bs, c1, Nat.max(c1, c2), h1, As.max.l(c1, c2))
    case False{}: mode.up(md, r2(Unit{}), senv, ke, m, r, bs, c2, Nat.max(c1, c2), h2, As.max.r(c1, c2))

def mode.if2.up(md: Mode, ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +c1: Nat, +c2: Nat, +cost: Nat,
  h1: Mode.Bound(md, r1(Unit{}), senv, ke, m, r, bs, c1),
  h2: Mode.Bound(md, r2(Unit{}), senv, ke, m, r, bs, c2),
  hl1: Le(c1, cost), hl2: Le(c2, cost)) ->
  Mode.Bound(md, Fa.Flat.if(ok, r1, r2), senv, ke, m, r, bs, cost):
  match ok:
    case True{}: mode.up(md, r1(Unit{}), senv, ke, m, r, bs, c1, cost, h1, hl1)
    case False{}: mode.up(md, r2(Unit{}), senv, ke, m, r, bs, c2, cost, h2, hl2)

def mode.flat.with(md: Mode, rf: Fa.Flat, f: Fl.Code -> Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cost: Nat,
  hstuck: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {rf == Fa.Flat{Fl.Code.stuck{}, bs2, u2} : Fa.Flat} -> Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost),
  hgo: @+c0: Fl.Code -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> {rf == Fa.Flat{c0, bs2, u2} : Fa.Flat} -> Mode.Bound(md, Fa.Flat{f(c0), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  Mode.Bound(md, Fa.Flat.with(rf, f), senv, ke, m, r, bs, cost):
  match rf hstuck hgo:
    case Fa.Flat{+c, +bs2, +u2} hs hg:
      Bwk.code.with.elim(fc => Mode.Bound(md, Fa.Flat{fc, bs2, u2}, senv, ke, m, r, bs, cost), c, f,
        ec => hs(bs2, u2, Equal.cong(Fl.Code, Fa.Flat, x => Fa.Flat{x, bs2, u2}, c, Fl.Code.stuck{}, ec)),
        +c0 => ec => hg(c0, bs2, u2, Equal.cong(Fl.Code, Fa.Flat, x => Fa.Flat{x, bs2, u2}, c, c0, ec)))

def mode.or.stuck(md: Mode, +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat, +ch: Nat, +cm: Nat, +cost: Nat,
  h1: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs1, u1}, se1, ke, m1, q, bs, ch),
  h2: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke, m2, q, bs1, cm),
  hsum: Le(Nat.add(ch, cm), cost)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md h1 h2:
    case Mode.top{} _ _: self.top.stuck(senv, ke, m, r, cost)
    case Mode.both{} b1 b2: flat.or.both.stuck(se1, m1, se2, m2, senv, ke, m, r, bs, bs1, u1, bs2, u2, ch, cm, cost, b1(Cd.Out{0, m1, Nil{}}), b2(r), hsum)

def mode.flat.or.of(md: Mode, r2: Fa.Flat, +c1: Fl.Code, +bs1: List<&2, Fl.Block>, +u1: Nat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  h1: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch),
  h2: @+q: Cd.Out -> Mode.Bound(md, r2, se2, ke, m2, q, bs1, cm),
  hsum: Le(Nat.add(ch, cm), cost),
  hgo: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+c2: Fl.Code -> {r2 == Fa.Flat{c2, bs2, u2} : Fa.Flat} ->
    (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
    (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
    Mode.Bound(md, Fa.Flat{f(c1, c2), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  Mode.Bound(md, Fa.Flat.or.of(r2, c1, f), senv, ke, m, r, bs, cost):
  match r2 h2 hgo:
    case Fa.Flat{+c2, +bs2, +u2} hb2 hg:
      Bwk.code.or.elim(
        fc => (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
              (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
              Mode.Bound(md, Fa.Flat{fc, bs2, u2}, senv, ke, m, r, bs, cost),
        c1, c2, f,
        e1 => e2 => h1a => h2a =>
          mode.or.stuck(md, se1, m1, se2, m2, senv, ke, m, r, bs, bs1, u1, bs2, u2, ch, cm, cost,
            +q => (%e1 : Mode.Bound(md, Fa.Flat{_, bs1, u1}, se1, ke, m1, q, bs, ch); h1a(q)),
            +q => (%e2 : Mode.Bound(md, Fa.Flat{_, bs2, u2}, se2, ke, m2, q, bs1, cm); h2a(q)), hsum),
        +a => +b => ea => eb => h1a => h2a =>
          %ea : Mode.Bound(md, Fa.Flat{f(_, b), bs2, u2}, senv, ke, m, r, bs, cost)
          %eb : Mode.Bound(md, Fa.Flat{f(c1, _), bs2, u2}, senv, ke, m, r, bs, cost)
          hg(bs2, u2, c2, {==}, h1a, h2a))(h1, hb2)

def mode.flat.or(md: Mode, r1: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, f: Fl.Code -> Fl.Code -> Fl.Code,
  +se1: Sl.Env, +m1: Nat, +se2: Sl.Env, +m2: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  h1: @+q: Cd.Out -> Mode.Bound(md, r1, se1, ke, m1, q, bs, ch),
  h2: @+bs1: List<&2, Fl.Block> -> @+u1: Nat -> @+q: Cd.Out -> Mode.Bound(md, next(bs1, u1), se2, ke, m2, q, bs1, cm),
  hsum: Le(Nat.add(ch, cm), cost),
  hgo: @+bs1: List<&2, Fl.Block> -> @+u1: Nat -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+c1: Fl.Code -> @+c2: Fl.Code ->
    {r1 == Fa.Flat{c1, bs1, u1} : Fa.Flat} -> {next(bs1, u1) == Fa.Flat{c2, bs2, u2} : Fa.Flat} ->
    (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se1, ke, m1, q, bs, ch)) ->
    (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c2, bs2, u2}, se2, ke, m2, q, bs1, cm)) ->
    Mode.Bound(md, Fa.Flat{f(c1, c2), bs2, u2}, senv, ke, m, r, bs, cost)) ->
  Mode.Bound(md, Fa.Flat.or(r1, next, f), senv, ke, m, r, bs, cost):
  match r1 h1 hgo:
    case Fa.Flat{+c1, +bs1, +u1} hb1 hg:
      mode.flat.or.of(md, next(bs1, u1), c1, bs1, u1, f, se1, m1, se2, m2, senv, ke, m, r, bs, ch, cm, cost, hb1, h2(bs1, u1), hsum,
        +bs2 => +u2 => +c2 => ec2 => hg(bs1, u1, bs2, u2, c1, c2, {==}, ec2))

def mode.step(md: Mode, +c: Fl.Code, +c0: Fl.Code, +senv: Sl.Env, +se2: Sl.Env, +ke: Nt.Exp, +m: Nat, +dm: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +d: Nat, +addw: Nat, +dtop: Nat, +dboth: Nat, +csub: Nat, +cost: Nat,
  ht_step: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), r)))),
  hw_step: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), r)))),
  hsub: Mode.Bound(md, Fa.Flat{c0, bs2, u2}, se2, ke, Nat.add(dm, m), r, bs, csub),
  +hcost: Le(Nat.add(Mode.pick(md, dtop, dboth), csub), cost),
  hd: Le(Nat.mul(Nms.n16(), d), Nms.n64()),
  htop: Le(Nat.mul(Nms.n16(), dm), dtop),
  hboth: Le(addw, Nat.mul(4n, dboth))) ->
  Mode.Bound(md, Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  match md hsub hcost:
    case Mode.top{} hs hc:
      self.top.step(c, senv, ke, m, r, d, dm, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), r)), csub, cost, ht_step, hs,
        Li.lin([d, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n64()}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}, {==}, (hd, {==})),
        Li.lin([dm, dtop, csub, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (htop, (hc, {==}))))
    case Mode.both{} hs +hc:
      both.step(c, c0, senv, se2, ke, m, Nat.add(dm, m), r, bs, bs2, u2, addw, csub, cost, hw_step, hs,
        Li.lin([addw, dboth, csub, cost], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{4n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.v{3n}}, {==}, (hboth, (hc, {==}))),
        Li.lin([dboth, csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hc, {==})))

def mode.leaf(md: Mode, +c: Fl.Code, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +d: Nat, +w0: Nat, +cost: Nat,
  ht: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Rto.Out.top(r))),
  hw: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(w0, Rln.Out.w(r))),
  hd: Le(Nat.mul(Nms.n16(), d), Nms.n64()),
  hwc: Le(w0, Nat.mul(4n, cost))) ->
  Mode.Bound(md, Fa.Flat{c, bs, u}, senv, ke, m, r, bs, cost):
  match md:
    case Mode.top{}:
      self.top.leaf(c, senv, ke, m, r, d, cost, ht,
        Li.lin([d, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n64()}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}, {==}, (hd, {==})))
    case Mode.both{}:
      both.leaf(c, senv, ke, m, r, bs, u, cost,
        Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), w0, cost, Rln.Out.w(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hw, (hwc, {==}))))

# BlockBound & Function helpers
# -----------------------------

def fun.of.zero.w(+f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  {Rln.Body.len(Cd.Fun.body(Sl.Fun.of(0n, f, n, c))) == 1n+Rln.Out.w(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})) : Nat}:
  Rln.out.body.len(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n)

def fun.of.zero.top(+f: Nt.Fn, +n: Nat, +c: Nt.Ins) ->
  {Rto.Body.top(Cd.Fun.body(Sl.Fun.of(0n, f, n, c))) == Rto.Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})) : Nat}:
  Rto.out.body.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n)

def gen.fun.w(g: Sl.Gen, +f: Nt.Fn, +nw: Nat) ->
  Le(Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, f, nw))), Nat.add(Nms.n45(), Nat.add(Nat.mul(8n, nw), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))))):
  match g:
    case Sl.Gen{+gc, +gm}: fun.of.w(gm, f, nw, gc)

def gen.fun.top(g: Sl.Gen, +f: Nt.Fn, +nw: Nat) ->
  Le(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, f, nw))), Nat.max(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))):
  match g:
    case Sl.Gen{+gc, +gm}: fun.of.top(gm, f, nw, gc)

def block.both.fun(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +rf: Fa.Flat, +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +bs: List<&2, Fl.Block>,
  +x1: Nat, +x2: Nat, +x3: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(rf)}) == Sl.Gen.fun(Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, nw), fn, nw) : Nt.Fun},
  +hnw: Le(nw, 4n),
  hb: BothBound(rf, senv, ke, nw, Cd.Out{0, nw, Nil{}}, bs, x1),
  ht: SelfTopBound(Bwk.Flat.c(rf), senv, ke, nw, Cd.Out{0, nw, Nil{}}, x3)) ->
  BlockBound(fn, w, nb, rf, bs, By.Fun.cost(nw, x1, x2, x3)):
  (hbw, hbt) = hb
  +g = Sl.Code.gen(Bwk.Flat.c(rf), senv, ke, nw)
  +fc = By.Fun.cost(nw, x1, x2, x3)
  +hlen = gen.fun.w(g, fn, nw)
  +htop = gen.fun.top(g, fn, nw)
  +hfc1 = Bwk.fun.cost.x1(nw, x1, x2, x3)
  +hfc3 = Bwk.fun.cost.x3(nw, x1, x2, x3)
  +hw_out : Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.w(Bwk.Flat.bs(rf))), Nat.add(Nat.mul(4n, fc), Blocks.w(bs))) =
    Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Blocks.w(Bwk.Flat.bs(rf)), nw, x1, fc, Blocks.w(bs)],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{3n}}, Li.Ex.v{1n}}}},
       Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{6n}}}},
       Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}],
      Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.v{6n}}, {==}, (hlen, (hbw, (hfc1, {==}))))
  +ht_self : Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), Nat.add(fc, Nms.n5256())) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))),
      Nat.max(Nat.add(Nat.mul(Nms.n16(), nw), Nat.add(x3, Nms.n64())), Nat.mul(Nms.n16(), nw)), Nat.add(fc, Nms.n5256()), ht,
      As.max.le(Nat.add(Nat.mul(Nms.n16(), nw), Nat.add(x3, Nms.n64())), Nat.mul(Nms.n16(), nw), Nat.add(fc, Nms.n5256()),
        Li.lin([nw, x3, fc], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n5000()}}}],
          Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n5256()}}, {==}, (hnw, (hfc3, {==}))),
        Li.lin([nw, fc], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hnw, {==}))))
  +ht_body : Le(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))), Nat.add(fc, Nms.n5256())) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))),
      Nat.mul(Nms.n16(), Nat.max(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))), Nat.add(fc, Nms.n5256()),
      Li.lin([Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Nat.max(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})))],
        [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (htop, {==})),
      mul16.max.le(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(fc, Nms.n5256()),
        Li.lin([nw, fc], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hnw, {==})),
        ht_self))
  +ht_bs : Le(Nat.mul(Nms.n16(), Blocks.top0(Bwk.Flat.bs(rf))), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))) =
    K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(Bwk.Flat.bs(rf))), Nat.max(Nat.add(x1, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), hbt,
      max.mono(Nat.add(x1, Nms.n5256()), Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
        Li.lin([nw, x1, fc], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n5256()}}, {==}, (hfc1, {==})),
        K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs)))))
  +ht_out : Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.top0(Bwk.Flat.bs(rf)))), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))) =
    mul16.max.le(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw))), Blocks.top0(Bwk.Flat.bs(rf)), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
      K.le.trans(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, fn, nw)))), Nat.add(fc, Nms.n5256()), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
        ht_body, As.max.l(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
      ht_bs)
  %Equal.sym(Nt.Fun, Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(rf)}), Sl.Gen.fun(g, fn, nw), efun) :
    K.P2(Le(Nat.add(Rln.Body.len(Cd.Fun.body(_)), Blocks.w(Bwk.Flat.bs(rf))), Nat.add(Nat.mul(4n, fc), Blocks.w(bs))),
         Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(_)), Blocks.top0(Bwk.Flat.bs(rf)))), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))
  (hw_out, ht_out)

def block.both.zero.simple(+fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +c: Fl.Code, +ins: Nt.Ins, +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat, +wb: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, c}) == Sl.Fun.of(0n, fn, nw, ins) : Nt.Fun},
  hw: Le(Rln.Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), wb),
  hwb: Le(1n+wb, Nat.mul(4n, cost)),
  ht: Le(Rto.Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), 8n)) ->
  BlockBound(fn, w, nb, Fa.Flat{c, bs, u}, bs, cost):
  %Equal.sym(Nt.Fun, Sl.Block.fun(Fl.Block{fn, w, nb, c}), Sl.Fun.of(0n, fn, nw, ins), efun) :
    K.P2(Le(Nat.add(Rln.Body.len(Cd.Fun.body(_)), Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(_)), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))
  %Equal.sym(Nat, Rln.Body.len(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), 1n+Rln.Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), fun.of.zero.w(fn, nw, ins)) :
    K.P2(Le(Nat.add(_, Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))
  %Equal.sym(Nat, Rto.Body.top(Cd.Fun.body(Sl.Fun.of(0n, fn, nw, ins))), Rto.Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), fun.of.zero.top(fn, nw, ins)) :
    K.P2(Le(Nat.add(1n+Rln.Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), Blocks.w(bs)), Nat.add(Nat.mul(4n, cost), Blocks.w(bs))),
         Le(Nat.mul(Nms.n16(), Nat.max(_, Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))
  (Li.lin([Rln.Out.w(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), wb, cost, Blocks.w(bs)],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}],
     Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hw, (hwb, {==}))),
   mul16.max.le(Rto.Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), Blocks.top0(bs), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
     K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}}))), Nat.add(cost, Nms.n5256()), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))),
       Li.lin([Rto.Out.top(Cd.Ins.code(ins, nw, Cd.Out{0, nw, Nil{}})), cost], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{8n}}],
         Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (ht, {==})),
       As.max.l(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))),
     As.max.r(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)))))

def block.both(f: Cd0.Code, +o: Fa.Place, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +nw: Nat, +kn: List<&2, By.Know>, +kf: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  efun: {Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u))}) == Sl.Gen.fun(Sl.Code.gen(Bwk.Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u)), senv, ke, nw), fn, nw) : Nt.Fun},
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hnw: Le(nw, 4n), +hkf: Le(2n, kf),
  hb: BothBound(Fa.Code.flat(f, o, fenv, n, bs, u), senv, ke, nw, Cd.Out{0, nw, Nil{}}, bs, x1),
  ht: SelfTopBound(Bwk.Flat.c(Fa.Code.flat(f, o, fenv, n, bs, u)), senv, ke, nw, Cd.Out{0, nw, Nil{}}, x3)) ->
  BlockBound(fn, w, nb, Fa.Code.flat(f, o, fenv, n, bs, u), bs, By.Block.cost(f, kn, nw, kf, x1, x2, x3)):
  Bwk.block.elim(
    d => {Sl.Block.fun(Fl.Block{fn, w, nb, Bwk.Flat.c(Fa.Code.flat(d, o, fenv, n, bs, u))}) == Sl.Gen.fun(Sl.Code.gen(Bwk.Flat.c(Fa.Code.flat(d, o, fenv, n, bs, u)), senv, ke, nw), fn, nw) : Nt.Fun} ->
      BothBound(Fa.Code.flat(d, o, fenv, n, bs, u), senv, ke, nw, Cd.Out{0, nw, Nil{}}, bs, x1) ->
      SelfTopBound(Bwk.Flat.c(Fa.Code.flat(d, o, fenv, n, bs, u)), senv, ke, nw, Cd.Out{0, nw, Nil{}}, x3) ->
      BlockBound(fn, w, nb, Fa.Code.flat(d, o, fenv, n, bs, u), bs, By.Block.cost(d, kn, nw, kf, x1, x2, x3)),
    f, kn, nw, kf, x1, x2, x3,
    +t => +ff => +p => ef => _ => _ =>
      +e1 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +e2 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p))
      +es = {[e1, e2, ke] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(e1), Simple(e2) && (Simple(ke) && True{}), atom.simple(senv, Fa.Atom.flat(fenv, ff), hs),
               K.and.i(Simple(e2), Simple(ke) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, p), hs), K.and.i(Simple(ke), True{}, hke, {==})))
      block.both.zero.simple(fn, w, nb, Fl.Code.apply{t, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, p)},
        Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t)}, es}, senv, ke, nw, bs, u,
        Nat.add(13n, Nat.add(kf, Nat.add(By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n)))), Nms.n28(), ef,
        jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes),
        Li.lin([kf, By.Atom.price(ff, kn, 1n), By.Atom.price(p, kn, 1n)], [Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{0n}}],
          Li.Ex.k{Nms.n29()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, (hkf, {==})),
        K.le.trans(Rto.Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), 8n,
          jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes),
          As.max.le(2n+nw, nw, 8n,
            Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==})),
            Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.v{0n}, Li.Ex.k{8n}, {==}, (hnw, {==}))))),
    +q => +ff => +a => ef => _ => _ =>
      +ef0 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, ff))
      +ea0 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +hef = atom.simple(senv, Fa.Atom.flat(fenv, ff), hs)
      +hea = atom.simple(senv, Fa.Atom.flat(fenv, a), hs)
      block.both.zero.simple(fn, w, nb, Fl.Code.app{q, Fa.Atom.flat(fenv, ff), Fa.Atom.flat(fenv, a)},
        Sl.Ins.app(q, ef0, ea0, ke), senv, ke, nw, bs, u,
        Nat.add(By.Two(q, Nms.n42(), Nms.n50()), Nat.add(kf, Nat.add(Nat.mul(5n, By.Atom.price(ff, kn, 1n)), By.Atom.price(a, kn, 1n)))), Nms.n106(), ef,
        ins.app.w(q, ef0, ea0, ke, nw, Cd.Out{0, nw, Nil{}}, hef, hea, hke),
        Li.lin([By.Two(q, Nms.n42(), Nms.n50()), kf, By.Atom.price(ff, kn, 1n), By.Atom.price(a, kn, 1n)],
          [Li.Hy{4n, Li.Ex.k{Nms.n42()}, Li.Ex.v{0n}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{1n}}],
          Li.Ex.k{Nms.n107()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, {==}, (Bwk.two.ge(q, Nms.n42(), Nms.n50(), {==}), (hkf, {==}))),
        K.le.trans(Rto.Out.top(Cd.Ins.code(Sl.Ins.app(q, ef0, ea0, ke), nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), 8n,
          ins.app.top(q, ef0, ea0, ke, nw, Cd.Out{0, nw, Nil{}}, hef, hea, hke),
          As.max.le(2n+nw, nw, 8n,
            Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==})),
            Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.v{0n}, Li.Ex.k{8n}, {==}, (hnw, {==}))))),
    +a => +b => ef => _ => _ =>
      +e1 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
      +e2 = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
      +es = {[e1, e2] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(e1), Simple(e2) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(e2), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
      +if_ins : Nt.Ins = Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke)}
      +o_if = Cd.Ins.code(if_ins, 1n+nw, Cd.Out{0, nw, Nil{}})
      +o_call = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if)
      +hw_if : Le(Rln.Out.w(o_if), Nms.n64()) =
        ins.if.simple.w(Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke), 1n+nw, Cd.Out{0, nw, Nil{}}, 6n, Nms.n36(), {==}, {==},
          +q => ins.stuck.w(1n+nw, q), ins.give.w(Nt.Exp.loc{nw}, ke, 1n+nw, Cd.Out{0, nw, Nil{}}, {==}, hke))
      +hw_call : Le(Rln.Out.w(o_call), Nms.n86()) =
        Li.lin([Rln.Out.w(o_call), Rln.Out.w(o_if)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}],
          Li.Ex.v{0n}, Li.Ex.k{Nms.n86()}, {==}, (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if, hes), (hw_if, {==})))
      +ht_if : Le(Rto.Out.top(o_if), 8n) =
        K.le.trans(Rto.Out.top(o_if), Nat.max(Nat.max(2n+nw, Nat.max(0n, 3n+nw)), nw), 8n,
          ins.if.simple.top(Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, ke), 1n+nw, Cd.Out{0, nw, Nil{}}, 0n, 3n+nw, {==}, {==},
            +q => (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+nw, q)), Rto.Out.top(q), ins.stuck.top(1n+nw, q)) : Le(_, Nat.max(0n, Rto.Out.top(q))); As.max.r(0n, Rto.Out.top(q))),
            ins.give.top(Nt.Exp.loc{nw}, ke, 1n+nw, Cd.Out{0, nw, Nil{}}, {==}, hke)),
          As.max.le(Nat.max(2n+nw, Nat.max(0n, 3n+nw)), nw, 8n,
            As.max.le(2n+nw, Nat.max(0n, 3n+nw), 8n,
              Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==})),
              As.max.le(0n, 3n+nw, 8n, {==}, Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==})))),
            Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.v{0n}, Li.Ex.k{8n}, {==}, (hnw, {==}))))
      +ht_call : Le(Rto.Out.top(o_call), 8n) =
        K.le.trans(Rto.Out.top(o_call), Nat.max(Nat.max(1n+nw, 1n+nw), Rto.Out.top(o_if)), 8n,
          call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, nw, 0n, nw, o_if, hes),
          As.max.le(Nat.max(1n+nw, 1n+nw), Rto.Out.top(o_if), 8n,
            As.max.le(1n+nw, 1n+nw, 8n,
              Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==})),
              Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (hnw, {==}))),
            ht_if))
      block.both.zero.simple(fn, w, nb, Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)},
        Nt.Ins.call{Sl.Rt.min(), es, if_ins}, senv, ke, nw, bs, u,
        Nat.add(Nms.n36(), Nat.add(Nat.mul(2n, kf), Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), Nms.n86(), ef, hw_call,
        Li.lin([kf, By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)], [Li.Hy{8n, Li.Ex.k{2n}, Li.Ex.v{0n}}],
          Li.Ex.k{Nms.n87()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n36()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, (hkf, {==})),
        ht_call),
    +a => +b => +c => +e => +as => ef3 => _ => _ =>
      block.both.zero.simple(fn, w, nb, Fl.Code.stuck{}, Sl.Ins.stuck(), senv, ke, nw, bs, u, 13n, 6n, ef3,
        ins.stuck.w(nw, Cd.Out{0, nw, Nil{}}), {==},
        (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), nw, Cd.Out{0, nw, Nil{}})), nw, ins.stuck.top(nw, Cd.Out{0, nw, Nil{}})) : Le(_, 8n);
         Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.v{0n}, Li.Ex.k{8n}, {==}, (hnw, {==})))),
    +d => ecost => ef => hb0 => ht0 =>
      (%Equal.sym(Nat, By.Block.cost(d, kn, nw, kf, x1, x2, x3), By.Fun.cost(nw, x1, x2, x3), ecost) : BlockBound(fn, w, nb, Fa.Code.flat(d, o, fenv, n, bs, u), bs, _);
       block.both.fun(fn, w, nb, Fa.Code.flat(d, o, fenv, n, bs, u), senv, ke, nw, bs, x1, x2, x3, ef, hnw, hb0, ht0)))(efun, hb, ht)

def held.env.len(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat) ->
  {List.length(&2, Nt.Exp, Sl.Held.env(n, x, l, i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, i)), p, Bwk.exp.loads.len(p, l, i))

def held.env.simple(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat, hx: {Simple(x) == True{} : Bool}, +hle: Le(Nat.add(n, i), Nms.n1000())) ->
  {ExpsSimple(Sl.Held.env(n, x, l, i)) == True{} : Bool}:
  match n hle:
    case 0n _: {==}
    case 1n+(+p) h0:
      +hp : Le(Nat.add(p, i), Nms.n1000()) =
        Li.lin([p, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.k{Nms.n1000()}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (h0, {==}))
      K.and.i(Simple(x), ExpsSimple(Sl.Exp.loads(p, l, i)), hx, exp.loads.simple(p, l, i, hp))

def env.of.n(+es: List<&2, Nt.Exp>) -> {Bwk.Env.n(Sl.Env.of(es)) == List.length(&2, Nt.Exp, es) : Nat}:
  Equal.trans(Nat, Bwk.Env.n(Sl.Env.with(es, Sl.Env{0n, Nil{}})), Nat.add(List.length(&2, Nt.Exp, es), 0n), List.length(&2, Nt.Exp, es),
    Bwk.env.with.n(es, Sl.Env{0n, Nil{}}), K.add.zero(List.length(&2, Nt.Exp, es)))

def env.of.simple(+es: List<&2, Nt.Exp>, h: {ExpsSimple(es) == True{} : Bool}) -> {ExpsSimple(Env.es(Sl.Env.of(es))) == True{} : Bool}:
  env.with.simple(es, Sl.Env{0n, Nil{}}, h, {==})

# Unified Mode helpers: call, push, hold (clo + exp), open, split, test, mat, more
# --------------------------------------------------------------------------------

def mode.call(md: Mode, fit: Maybe<&2, List<&2, Fl.Atom>>, +ds: List<&2, Bool>, +fn: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat,
  efit: {Fa.Atoms.fit(ds, as) == fit : Maybe<&2, List<&2, Fl.Atom>>},
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  hc: Le(Nat.add(Mode.pick(md, 0n, Nms.n20()), Nat.mul(Mode.pick(md, Nms.n16(), Nms.n31()), List.length(&2, Fl.Atom, as))), Nat.mul(Mode.pick(md, 1n, 4n), cost))) ->
  Mode.Bound(md, Fa.Flat{Fa.Call.code(fit, fn, as, n), bs, u}, senv, ke, m, r, bs, cost):
  match md fit efit hc:
    case Mode.top{} Some{+xs} _ _:
      +es = Sl.Atom.exps.then(senv, xs, [ke])
      +hes = exps.simple.app(Sl.Atom.exps(senv, xs), [ke], atoms.simple(senv, xs, hs), K.and.i(Simple(ke), True{}, hke, {==}))
      self.top.leaf(Fl.Code.jump{Nt.Fn.call(fn), xs}, senv, ke, m, r, 2n, cost,
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, hes),
        Li.lin([cost], Nil{}, Li.Ex.k{Nms.n32()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n64()}}, {==}, {==}))
    case Mode.both{} Some{+xs} eqxs hc0:
      +es : List<&2, Nt.Exp> = List.append(&2, Nt.Exp, Sl.Atom.exps(senv, xs), [ke])
      +hes = exps.simple.app(Sl.Atom.exps(senv, xs), [ke], atoms.simple(senv, xs, hs), K.and.i(Simple(ke), True{}, hke, {==}))
      +elen : {List.length(&2, Nt.Exp, es) == Nat.add(List.length(&2, Fl.Atom, xs), 1n) : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n), Nat.add(List.length(&2, Fl.Atom, xs), 1n),
          K.len.app(Nt.Exp, Sl.Atom.exps(senv, xs), [ke]),
          Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), List.length(&2, Fl.Atom, xs), Bwk.atom.exps.len(senv, xs)))
      +hj : Le(Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), Nat.add(4n, Nat.add(Nat.mul(8n, Nat.add(List.length(&2, Fl.Atom, xs), 1n)), Rln.Out.w(r)))) =
        (%elen : Le(Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), Nat.add(4n, Nat.add(Nat.mul(8n, _), Rln.Out.w(r))));
         jump.put.w(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, hes))
      both.leaf(Fl.Code.jump{Nt.Fn.call(fn), xs}, senv, ke, m, r, bs, u, cost,
        Li.lin([Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r)), List.length(&2, Fl.Atom, xs), List.length(&2, Fl.Atom, as), cost, Rln.Out.w(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}}, Li.Ex.v{4n}}}},
           Li.Hy{8n, Li.Ex.v{1n}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n31(), Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==},
          (hj, (atoms.fit.len(ds, as, xs, eqxs), (hc0, {==})))))
    case Mode.top{} None{} _ hc0:
      +ht = atoms.list.top(as, n, senv, ke, m, r, 2n, hs, ListCont.jump{Nt.Fn.tree(fn), Nil{}},
        +p => _ => +se2 => +m2 => +hs2 =>
          jump.put.top([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(fn)}, 0n, m2, r,
            K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
      self.top.leaf(Fa.Atoms.list(as, n, p => _ => Fl.Code.jump{Nt.Fn.tree(fn), [p]}), senv, ke, m, r, Nat.add(List.length(&2, Fl.Atom, as), 2n), cost, ht,
        Li.lin([List.length(&2, Fl.Atom, as), cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}],
          Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}, {==},
          ((%Equal.sym(Nat, Nat.mul(1n, cost), Nat.add(cost, 0n), {==}) : Le(Nat.mul(Nms.n16(), List.length(&2, Fl.Atom, as)), _); hc0), {==})))
    case Mode.both{} None{} _ hc0:
      +hal = atoms.list.w(as, n, senv, ke, m, r, Nms.n20(), hs, ListCont.jump{Nt.Fn.tree(fn), Nil{}},
        +p => _ => +se2 => +m2 => +hs2 =>
          jump.put.w([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(fn)}, 0n, m2, r,
            K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
      both.leaf(Fa.Atoms.list(as, n, p => m0 => Fl.Code.jump{Nt.Fn.tree(fn), [p]}), senv, ke, m, r, bs, u, cost,
        Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Atoms.list(as, n, p => m0 => Fl.Code.jump{Nt.Fn.tree(fn), [p]}), senv, ke, m)), m, r)), List.length(&2, Fl.Atom, as), cost, Rln.Out.w(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n31(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.v{3n}}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n31(), Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hal, (hc0, {==}))))

def mode.chain.step(md: Mode, +c: Fl.Code, +c0: Fl.Code, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +cb: Fl.Code, +bs0: List<&2, Fl.Block>, +u0: Nat, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +d: Nat, +addw: Nat, +bf: Nat, +csub: Nat, +cost: Nat,
  hblk: Mode.Block(md, fn, w, nb, Fa.Flat{cb, bs0, u0}, bs, bf),
  ht_step: Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.max(Nat.add(d, m), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke2, 1n+m)), 1n+m, r)))),
  hw_step: Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c, senv, ke, m)), m, r)), Nat.add(addw, Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke2, 1n+m)), 1n+m, r)))),
  hsub: Mode.Bound(md, Fa.Flat{c0, bs2, u2}, se2, ke2, 1n+m, r, Con{Fl.Block{fn, w, nb, cb}, bs0}, csub),
  hd: Le(Nat.mul(Nms.n16(), d), Nms.n64()),
  htop: Le(Nat.add(Nms.n16(), csub), cost),
  hcw: Le(Nat.add(addw, Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  Mode.Bound(md, Fa.Flat{c, bs2, u2}, senv, ke, m, r, bs, cost):
  match md hblk hsub:
    case Mode.top{} _ hs:
      self.top.step(c, senv, ke, m, r, d, 1n, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke2, 1n+m)), 1n+m, r)), csub, cost, ht_step, hs,
        Li.lin([d, cost], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n64()}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}, {==}, (hd, {==})), htop)
    case Mode.both{} Tuple{hbw, hbt} hs:
      both.chain.step(c, c0, Fl.Block{fn, w, nb, cb}, bs0, se2, ke2, 1n+m, senv, ke, m, r, bs, bs2, u2, addw, bf, csub, cost, hw_step, hbw, hbt, hs, hcw, hbf, hcs)

def mode.chain.stuck(md: Mode, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +cb: Fl.Code, +bs0: List<&2, Fl.Block>, +u0: Nat, +se2: Sl.Env, +ke2: Nt.Exp, +m2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +bf: Nat, +csub: Nat, +cost: Nat,
  hblk: Mode.Block(md, fn, w, nb, Fa.Flat{cb, bs0, u0}, bs, bf),
  hsub: Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, se2, ke2, m2, r, Con{Fl.Block{fn, w, nb, cb}, bs0}, csub),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub)), Nat.mul(4n, cost)),
  hbf: Le(bf, cost), hcs: Le(csub, cost)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.stuck{}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md hblk hsub:
    case Mode.top{} _ _: self.top.stuck(senv, ke, m, r, cost)
    case Mode.both{} Tuple{hbw, hbt} hs:
      both.chain.stuck(Fl.Block{fn, w, nb, cb}, bs0, se2, ke2, m2, senv, ke, m, r, bs, bs2, u2, bf, csub, cost, hbw, hbt, hs, hcw0, hbf, hcs)

def mode.push.blk(+md: Mode, rb: Fa.Flat, +o: Fa.Place, +nb: Nat, +cas: List<&2, Fl.Atom>,
  rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  hblk: @+fn: Nt.Fn -> Mode.Block(md, fn, Fl.Way.frame{}, nb, rb, bs, bf),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2), senv, Nt.Exp.loc{m}, 1n+m, r, bs2, csub),
  +htop: Le(Nat.add(Nms.n16(), csub), cost),
  +hcw: Le(Nat.add(Nms.n44(), Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  +hbf: Le(bf, cost), +hcs: Le(csub, cost)) ->
  Mode.Bound(md, Fa.Flat.block(rb, o, Fl.Way.frame{}, nb, f => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), c => Fl.Code.push{f, cas, c})), senv, ke, m, r, bs, cost):
  match rb hblk:
    case Fa.Flat{+cb, +bs0, +u0} hbl:
      +fn = Fa.Place.fn(o, u0)
      +hbl0 = hbl(fn)
      +bs1 : List<&2, Fl.Block> = Con{Fl.Block{fn, Fl.Way.frame{}, nb, cb}, bs0}
      +hr0 = hrest(bs1, 1n+u0)
      +hcw0 : Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub)), Nat.mul(4n, cost)) =
        Li.lin([bf, csub, cost],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n44()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}],
          Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}, {==}, (hcw, {==}))
      mode.flat.with(md, rest(bs1, 1n+u0), c => Fl.Code.push{fn, cas, c}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 =>
          mode.chain.stuck(md, fn, Fl.Way.frame{}, nb, cb, bs0, u0, senv, Nt.Exp.loc{m}, 1n+m, senv, ke, m, r, bs, bs2, u2, bf, csub, cost, hbl0,
            (%ec0 : Mode.Bound(md, _, senv, Nt.Exp.loc{m}, 1n+m, r, bs1, csub); hr0), hcw0, hbf, hcs),
        +c0 => +bs2 => +u2 => ec0 =>
          +mf = Nat.add(2n, List.length(&2, Fl.Atom, cas))
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{mf, fn}}, Con{ke, Sl.Atom.exps(senv, cas)}}
          +hes = K.and.i(True{}, Simple(ke) && ExpsSimple(Sl.Atom.exps(senv, cas)), {==}, K.and.i(Simple(ke), ExpsSimple(Sl.Atom.exps(senv, cas)), hke, atoms.simple(senv, cas, hs)))
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m)), 1n+m, r)
          +eg = Bwk.gen.with.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m), mf, d => Nt.Ins.cell{Nt.Cell.frame{}, es, d})
          +ht_step : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), m, r)), Nat.max(3n+m, Rto.Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.frame{}, es, Bwk.Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m))}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(3n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)),
               Nat.max(Nat.max(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), m)), Rto.Out.top(sub)), Nat.max(3n+m, Rto.Out.top(sub)),
               cell.put.top(Nt.Cell.frame{}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), m)), 3n+m, Rto.Out.top(sub), Rto.Out.top(sub),
                 As.max.le(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), m), 3n+m,
                   Li.lin([m], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, {==}, {==}),
                   (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), List.length(&2, Fl.Atom, cas), Bwk.atom.exps.len(senv, cas)) : Le(Nat.add(2n+_, m), 3n+m);
                    Li.lin([List.length(&2, Fl.Atom, cas), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}],
                      Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, {==}, (hle1, {==})))),
                 K.le.refl(Rto.Out.top(sub)))))
          +hw_step : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), m, r)), Nat.add(Nms.n44(), Rln.Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.push{fn, cas, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.frame{}, es, Bwk.Gen.c(Sl.Code.gen(c0, senv, Nt.Exp.loc{m}, 1n+m))}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n44(), Rln.Out.w(sub)));
             Li.lin([Rln.Out.w(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)), List.length(&2, Fl.Atom, cas), Rln.Out.w(sub)],
               [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}},
                Li.Hy{12n, Li.Ex.v{1n}, Li.Ex.k{1n}}],
               Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n44()}, Li.Ex.v{2n}}, {==},
               ((%Bwk.atom.exps.len(senv, cas) : Le(Rln.Out.w(Cd.Cell.put(Nt.Cell.frame{}, es, m, sub)), Nat.add(8n, Nat.add(Nat.mul(12n, 2n+_), Rln.Out.w(sub))));
                 cell.put.w(Nt.Cell.frame{}, es, m, sub, hes)), (hle1, {==}))))
          mode.chain.step(md, Fl.Code.push{fn, cas, c0}, c0, fn, Fl.Way.frame{}, nb, cb, bs0, u0, senv, Nt.Exp.loc{m}, 1n+m, senv, ke, m, r, bs, bs2, u2,
            3n, Nms.n44(), bf, csub, cost, hbl0, ht_step, hw_step, (%ec0 : Mode.Bound(md, _, senv, Nt.Exp.loc{m}, 1n+m, r, bs1, csub); hr0),
            {==}, htop, hcw, hbf, hcs))

def mode.push(md: Mode, cp: Fa.Caps, +o: Fa.Place,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hle1: Le(List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), 1n),
  hblk: @+fn: Nt.Fn -> Mode.Block(md, fn, Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), body(Bwk.Caps.env(cp), 1n+List.length(&2, Fl.Atom, Bwk.Caps.as(cp))), bs, bf),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2), senv, Nt.Exp.loc{m}, 1n+m, r, bs2, csub),
  +htop: Le(Nat.add(Nms.n16(), csub), cost),
  +hcw: Le(Nat.add(Nms.n44(), Nat.add(Nat.mul(4n, bf), Nat.mul(4n, csub))), Nat.mul(4n, cost)),
  +hbf: Le(bf, cost), +hcs: Le(csub, cost)) ->
  Mode.Bound(md, Fa.Flat.push(cp, o, body, rest), senv, ke, m, r, bs, cost):
  match cp hle1 hblk:
    case Fa.Caps{+cas, +cenv} h1 hbl:
      mode.push.blk(md, body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, 1n+List.length(&2, Fl.Atom, cas), cas, rest,
        senv, ke, m, r, bs, bf, csub, cost, hs, hke, h1, hbl, hrest, htop, hcw, hbf, hcs)

# Unified HoldKind (clo + exp)
type HoldKind is Data:
  HoldKind.clo{q: Bool}
  HoldKind.exp{}

def HoldKind.way(hk: HoldKind) -> Fl.Way:
  match hk:
    case HoldKind.clo{q}: Fl.Way.fun{q}
    case HoldKind.exp{}: Fl.Way.exp{}

def HoldKind.val(hk: HoldKind, fn: Nt.Fn) -> Fl.Val:
  match hk:
    case HoldKind.clo{_}: Fl.Val.fun{fn, Fl.Val.nil{}}
    case HoldKind.exp{}: Fl.Val.exp{fn, Fl.Val.nil{}}

def HoldKind.op(hk: HoldKind, fn: Nt.Fn, cas: List<&2, Fl.Atom>) -> Fl.Op:
  match hk:
    case HoldKind.clo{_}: Fl.Op.fun{fn, cas}
    case HoldKind.exp{}: Fl.Op.exp{fn, cas}

def HoldKind.cell(hk: HoldKind) -> Nt.Cell:
  match hk:
    case HoldKind.clo{_}: Nt.Cell.fun{}
    case HoldKind.exp{}: Nt.Cell.exp{}

def HoldKind.nb(hk: HoldKind, k: Nat) -> Nat:
  match hk:
    case HoldKind.clo{_}: 1n+k
    case HoldKind.exp{}: k

def HoldKind.flat(hk: HoldKind, cp: Fa.Caps, o: Fa.Place, n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat) -> Fa.Flat:
  match hk:
    case HoldKind.clo{q}: Fa.Flat.clo(cp, o, q, n, body, rest)
    case HoldKind.exp{}: Fa.Flat.exp(cp, o, n, body, rest)

def hold.op.ins(hk: HoldKind, +fn: Nt.Fn, +a0: Fl.Atom, +as: List<&2, Fl.Atom>, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +c: Fl.Code) ->
  {Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c}, senv, ke, m)) ==
   Nt.Ins.cell{HoldKind.cell(hk), Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a0), Sl.Atom.exps(senv, as)}}, Bwk.Gen.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m))} : Nt.Ins}:
  match hk:
    case HoldKind.clo{_}:
      Bwk.gen.with.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.fun{fn, Con{a0, as}}), d => Sl.Op.ins(Fl.Op.fun{fn, Con{a0, as}}, senv, m, d))
    case HoldKind.exp{}:
      Bwk.gen.with.c(Sl.Code.gen(c, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m), Fl.Op.room(Fl.Op.exp{fn, Con{a0, as}}), d => Sl.Op.ins(Fl.Op.exp{fn, Con{a0, as}}, senv, m, d))

def mode.hold.nil(md: Mode, +rf: Fa.Flat, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +cb: Fl.Code, +bs0: List<&2, Fl.Block>, +u0: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bf: Nat, +c0: Nat, +cost0: Nat,
  hblk: Mode.Block(md, fn, w, nb, Fa.Flat{cb, bs0, u0}, bs, bf),
  hr0: Mode.Bound(md, rf, senv, ke, m, r, Con{Fl.Block{fn, w, nb, cb}, bs0}, c0),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0)) ->
  Mode.Bound(md, rf, senv, ke, m, r, bs, cost0):
  match md hblk hr0:
    case Mode.top{} _ h0: self.top.up(Bwk.Flat.c(rf), senv, ke, m, r, c0, cost0, h0, hc00)
    case Mode.both{} Tuple{hbw, hbt} h0:
      both.hold.nil(rf, Fl.Block{fn, w, nb, cb}, bs0, senv, ke, m, r, bs, bf, c0, cost0, hbw, hbt, h0, hcw0, hbf0, hc00)

def mode.hold.blk(+md: Mode, +hk: HoldKind, rb: Fa.Flat, +o: Fa.Place, +nb: Nat, cas: List<&2, Fl.Atom>, +n: Nat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, cas) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, cas), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> Mode.Block(md, fn, HoldKind.way(hk), nb, rb, bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2, Fl.Atom.imm{HoldKind.val(hk, fn)}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  htop1: Le(Nat.add(Nms.n16(), c1), cost1),
  +hcw1: Le(Nat.add(Nms.n32(), Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  +hbf1: Le(bf, cost1), +hc11: Le(c1, cost1)) ->
  Mode.Bound(md, Fa.Flat.block(rb, o, HoldKind.way(hk), nb, +f => bs2 => u2 => Fa.Flat.hold(cas, HoldKind.val(hk, f), HoldKind.op(hk, f, cas), n, rest(bs2, u2))),
    senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match rb cas hblk ecnt hle1:
    case Fa.Flat{+cb, +bs0, +u0} Nil{} hbl e0 _:
      +fn = Fa.Place.fn(o, u0)
      +bs1 : List<&2, Fl.Block> = Con{Fl.Block{fn, HoldKind.way(hk), nb, cb}, bs0}
      %e0 : Mode.Bound(md, rest(bs1, 1n+u0, Fl.Atom.imm{HoldKind.val(hk, fn)}, n), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      mode.hold.nil(md, rest(bs1, 1n+u0, Fl.Atom.imm{HoldKind.val(hk, fn)}, n), fn, HoldKind.way(hk), nb, cb, bs0, u0, senv, ke, m, r, bs, bf, c0, cost0,
        hbl(fn), hr0(fn, bs1, 1n+u0), hcw0, hbf0, hc00)
    case Fa.Flat{+cb, +bs0, +u0} Con{+a0, +as} hbl e1 h1:
      +fn = Fa.Place.fn(o, u0)
      +hbl0 = hbl(fn)
      +bs1 : List<&2, Fl.Block> = Con{Fl.Block{fn, HoldKind.way(hk), nb, cb}, bs0}
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hr10 = hr1(bs1, 1n+u0)
      +hcw00 : Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1)), Nat.mul(4n, cost1)) =
        Li.lin([bf, c1, cost1],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}],
          Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.v{2n}}, {==}, (hcw1, {==}))
      %e1 : Mode.Bound(md, Fa.Flat.with(rest(bs1, 1n+u0, Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c}), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(_, 0n), cost0, cost1))
      mode.flat.with(md, rest(bs1, 1n+u0, Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c}, senv, ke, m, r, bs, cost1,
        +bs2 => +u2 => ec0 =>
          mode.chain.stuck(md, fn, HoldKind.way(hk), nb, cb, bs0, u0, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, bf, c1, cost1, hbl0,
            (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs1, c1); hr10), hcw00, hbf1, hc11),
        +c00 => +bs2 => +u2 => ec0 =>
          +es : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), fn}}, Con{Sl.Atom.exp(senv, a0), Sl.Atom.exps(senv, as)}}
          +hes = K.and.i(True{}, Simple(Sl.Atom.exp(senv, a0)) && ExpsSimple(Sl.Atom.exps(senv, as)), {==},
                   K.and.i(Simple(Sl.Atom.exp(senv, a0)), ExpsSimple(Sl.Atom.exps(senv, as)), atom.simple(senv, a0, hs), atoms.simple(senv, as, hs)))
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c00, se2, ke, 1n+m)), 1n+m, r)
          +eg = hold.op.ins(hk, fn, a0, as, senv, ke, m, c00)
          +ht_step : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c00}, senv, ke, m)), m, r)), Nat.max(2n+m, Rto.Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c00}, senv, ke, m)), Nt.Ins.cell{HoldKind.cell(hk), es, Bwk.Gen.c(Sl.Code.gen(c00, se2, ke, 1n+m))}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(Cd.Cell.put(HoldKind.cell(hk), es, m, sub)),
               Nat.max(Nat.max(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), m)), Rto.Out.top(sub)), Nat.max(2n+m, Rto.Out.top(sub)),
               cell.put.top(HoldKind.cell(hk), es, m, sub, hes),
               max.mono(Nat.max(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), m)), 2n+m, Rto.Out.top(sub), Rto.Out.top(sub),
                 As.max.le(1n+m, Nat.add(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), m), 2n+m,
                   K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)),
                   (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, as)), List.length(&2, Fl.Atom, as), Bwk.atom.exps.len(senv, as)) : Le(Nat.add(2n+_, m), 2n+m);
                    Li.lin([List.length(&2, Fl.Atom, as), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{0n}}],
                      Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, {==}, (h1, {==})))),
                 K.le.refl(Rto.Out.top(sub)))))
          +hw_step : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c00}, senv, ke, m)), m, r)), Nat.add(Nms.n32(), Rln.Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c00}, senv, ke, m)), Nt.Ins.cell{HoldKind.cell(hk), es, Bwk.Gen.c(Sl.Code.gen(c00, se2, ke, 1n+m))}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n32(), Rln.Out.w(sub)));
             Li.lin([Rln.Out.w(Cd.Cell.put(HoldKind.cell(hk), es, m, sub)), List.length(&2, Fl.Atom, as), Rln.Out.w(sub)],
               [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}},
                Li.Hy{12n, Li.Ex.v{1n}, Li.Ex.k{0n}}],
               Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.v{2n}}, {==},
               ((%Bwk.atom.exps.len(senv, as) : Le(Rln.Out.w(Cd.Cell.put(HoldKind.cell(hk), es, m, sub)), Nat.add(8n, Nat.add(Nat.mul(12n, 2n+_), Rln.Out.w(sub))));
                 cell.put.w(HoldKind.cell(hk), es, m, sub, hes)), (h1, {==}))))
          mode.chain.step(md, Fl.Code.op{HoldKind.op(hk, fn, Con{a0, as}), c00}, c00, fn, HoldKind.way(hk), nb, cb, bs0, u0, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2,
            2n, Nms.n32(), bf, c1, cost1, hbl0, ht_step, hw_step, (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs1, c1); hr10),
            {==}, htop1, hcw1, hbf1, hc11))

def mode.hold(md: Mode, hk: HoldKind, cp: Fa.Caps, +o: Fa.Place, +n: Nat,
  body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +cnt: Nat, +bf: Nat, +c0: Nat, +c1: Nat, +cost0: Nat, +cost1: Nat,
  ecnt: {List.length(&2, Fl.Atom, Bwk.Caps.as(cp)) == cnt : Nat},
  +hle1: Le(List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), 1n),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hblk: @+fn: Nt.Fn -> Mode.Block(md, fn, HoldKind.way(hk), HoldKind.nb(hk, List.length(&2, Fl.Atom, Bwk.Caps.as(cp))), body(Bwk.Caps.env(cp), HoldKind.nb(hk, List.length(&2, Fl.Atom, Bwk.Caps.as(cp)))), bs, bf),
  hr0: @+fn: Nt.Fn -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2, Fl.Atom.imm{HoldKind.val(hk, fn)}, n), senv, ke, m, r, bs2, c0),
  hr1: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Mode.Bound(md, rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs2, c1),
  hcw0: Le(Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c0)), Nat.mul(4n, cost0)),
  hbf0: Le(bf, cost0), hc00: Le(c0, cost0),
  htop1: Le(Nat.add(Nms.n16(), c1), cost1),
  hcw1: Le(Nat.add(Nms.n32(), Nat.add(Nat.mul(4n, bf), Nat.mul(4n, c1))), Nat.mul(4n, cost1)),
  hbf1: Le(bf, cost1), hc11: Le(c1, cost1)) ->
  Mode.Bound(md, HoldKind.flat(hk, cp, o, n, body, rest), senv, ke, m, r, bs, Bool.pick(Nat, Nat.is_eq(cnt, 0n), cost0, cost1)):
  match hk cp ecnt hle1 hblk hr0:
    case HoldKind.clo{+q} Fa.Caps{+cas, +cenv} e0 h1 hbl h0:
      mode.hold.blk(md, HoldKind.clo{q}, body(cenv, 1n+List.length(&2, Fl.Atom, cas)), o, 1n+List.length(&2, Fl.Atom, cas), cas, n, rest,
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, e0, h1, hs, hbl, h0, hr1, hcw0, hbf0, hc00, htop1, hcw1, hbf1, hc11)
    case HoldKind.exp{} Fa.Caps{+cas, +cenv} e0 h1 hbl h0:
      mode.hold.blk(md, HoldKind.exp{}, body(cenv, List.length(&2, Fl.Atom, cas)), o, List.length(&2, Fl.Atom, cas), cas, n, rest,
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, e0, h1, hs, hbl, h0, hr1, hcw0, hbf0, hc00, htop1, hcw1, hbf1, hc11)

def mode.open(+md: Mode, k: By.Know, s: Fa.Sym, +n: Nat, +late: Bool,
  body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat,
  -costf: By.Know -> By.Know -> Bool -> Nat,
  +csub: Nat, +oc: Nat,
  ecsub: {costf(By.Know.loc(Mode.r(md)), By.Know.loc(Mode.r(md)), False{}) == csub : Nat},
  +eoc: {By.Open.cost(k, Mode.r(md), Mode.o(md), late, costf) == oc : Nat},
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hm: Bwk.SymMatch(k, s),
  hlist: @+k1: By.Know -> @+k2: By.Know -> @+s1: Fa.Sym -> @+s2: Fa.Sym ->
    Bwk.SymMatch(k1, s1) -> Bwk.SymMatch(k2, s2) -> Mode.Bound(md, body(s1, s2, n), senv, ke, m, r, bs, costf(k1, k2, late)),
  +hatom: Mode.Bound(md, body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n),
    Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, bs, csub)) ->
  Mode.Bound(md, Fa.Flat.open(s, n, body), senv, ke, m, r, bs, By.Open.cost(k, Mode.r(md), Mode.o(md), late, costf)):
  match k s eoc hm:
    case By.Know.list{+k1, +k2} Fa.Sym.list{_, +s1, +s2} _ Tuple{h1, h2}:
      hlist(k1, k2, s1, s2, h1, h2)
    case +k0 Fa.Sym.atom{+a} eoc0 hm0:
      +hge : Le(Nat.add(Nat.add(12n, Nat.mul(4n, Mode.r(md))), csub), oc) =
        (%eoc0 : Le(Nat.add(Nat.add(12n, Nat.mul(4n, Mode.r(md))), csub), _); Bwk.open.cost.ge(Mode.r(md), Mode.o(md), k0, late, costf, csub, ecsub, a, hm0))
      +hct : Le(csub, oc) =
        Li.lin([Nat.add(12n, Nat.mul(4n, Mode.r(md))), csub, oc], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      +hge2 : Le(Nat.add(Mode.pick(md, Nms.n32(), Nms.n16()), csub), oc) =
        (%mode.open.base(md) : Le(Nat.add(_, csub), oc); hge)
      +se2 = Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)
      +ea = Sl.Atom.exp(senv, a)
      +hea = K.and.i(Simple(ea), True{}, atom.simple(senv, a, hs), {==})
      %Equal.sym(Nat, By.Open.cost(k0, Mode.r(md), Mode.o(md), late, costf), oc, eoc0) :
        Mode.Bound(md, Fa.Flat.with(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}), senv, ke, m, r, bs, _)
      mode.flat.with(md, body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, senv, ke, m, r, bs, oc,
        +bs2 => +u2 => ec0 =>
          mode.stuck.from(md, se2, ke, 2n+m, senv, ke, m, r, bs, bs2, u2, csub, oc, (%ec0 : Mode.Bound(md, _, se2, ke, 2n+m, r, bs, csub); hatom), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m)), 2n+m, r)
          +o1 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub)
          +o2 = Cd.Call.put([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o1)
          +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), 0n, d => Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], d}})
          +ht_step : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), m, r)), Nat.max(2n+m, Rto.Out.top(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))}}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(o2), Nat.max(Nat.max(1n+m, 1n+m), Rto.Out.top(o1)), Nat.max(2n+m, Rto.Out.top(sub)),
               call.put.top([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o1, hea),
               As.max.le(Nat.max(1n+m, 1n+m), Rto.Out.top(o1), Nat.max(2n+m, Rto.Out.top(sub)),
                 K.le.trans(Nat.max(1n+m, 1n+m), 2n+m, Nat.max(2n+m, Rto.Out.top(sub)),
                   As.max.le(1n+m, 1n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))), As.max.l(2n+m, Rto.Out.top(sub))),
                 K.le.trans(Rto.Out.top(o1), Nat.max(Nat.max(2n+m, 2n+m), Rto.Out.top(sub)), Nat.max(2n+m, Rto.Out.top(sub)),
                   call.put.top([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub, hea),
                   max.mono(Nat.max(2n+m, 2n+m), 2n+m, Rto.Out.top(sub), Rto.Out.top(sub), As.max.le(2n+m, 2n+m, 2n+m, K.le.refl(2n+m), K.le.refl(2n+m)), K.le.refl(Rto.Out.top(sub)))))))
          +hw_step : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), m, r)), Nat.add(Nms.n30(), Rln.Out.w(sub))) =
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.open{a, c0}, senv, ke, m)), Nt.Ins.call{Sl.Rt.head(), [ea], Nt.Ins.call{Sl.Rt.tail(), [ea], Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))}}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n30(), Rln.Out.w(sub)));
             Li.lin([Rln.Out.w(o2), Rln.Out.w(o1), Rln.Out.w(sub)],
               [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.v{2n}}}],
               Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n30()}, Li.Ex.v{2n}}, {==},
               (call.put.w([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, m, 0n, m, o1, hea),
                (call.put.w([ea], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+m, 0n, 1n+m, sub, hea), {==}))))
          mode.step(md, Fl.Code.open{a, c0}, c0, senv, se2, ke, m, 2n, r, bs, bs2, u2, 2n, Nms.n30(), Nms.n32(), Nms.n16(), csub, oc,
            ht_step, hw_step, (%ec0 : Mode.Bound(md, _, se2, ke, 2n+m, r, bs, csub); hatom), hge2, {==}, {==}, {==}))
    case By.Know.at{+w} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(Mode.Bound(md, Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.at{w}, Mode.r(md), Mode.o(md), late, costf)), e)
    case By.Know.lab{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(Mode.Bound(md, Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.lab{}, Mode.r(md), Mode.o(md), late, costf)), e)
    case By.Know.nil{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(Mode.Bound(md, Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.nil{}, Mode.r(md), Mode.o(md), late, costf)), e)
    case By.Know.imm{} Fa.Sym.list{+l0, +s1, +s2} _ e:
      Empty.absurd(Mode.Bound(md, Fa.Flat.open(Fa.Sym.list{l0, s1, s2}, n, body), senv, ke, m, r, bs, By.Open.cost(By.Know.imm{}, Mode.r(md), Mode.o(md), late, costf)), e)

# If-branch primitives (top16 & both.w)
# -------------------------------------

def ins.if.simple.top16(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  +hx: {Simple(x) == True{} : Bool}, +hy: {Simple(y) == True{} : Bool},
  ha: @+q: Cd.Out -> Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(a, n, q))), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(q)))),
  hb: Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(b, n, r))), Nat.max(tb, Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, a, b}, n, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 1n+n), Nat.max(ta, tb)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(y, ok, u, st)
  +M = Nat.max(Nat.mul(Nms.n16(), 1n+n), Nat.max(ta, tb))
  +R = Nat.max(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, n, qy), qy, simple.need.true(x, n, qy, hx)) : Le(Nat.mul(Nms.n16(), Rto.Out.top(_)), R)
  +hm : Le(Nat.mul(Nms.n16(), Rto.Out.top(m)), R) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(m)), Nat.max(tb, Nat.mul(Nms.n16(), Rto.Out.top(r))), R, hb,
      max.mono(tb, M, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
        K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(Nat.mul(Nms.n16(), 1n+n), Nat.max(ta, tb))), K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
  +hh : Le(Nat.mul(Nms.n16(), Rto.Out.top(h)), R) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(h)), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(m))), R, ha(m),
      As.max.le(ta, Nat.mul(Nms.n16(), Rto.Out.top(m)), R,
        K.le.trans(ta, M, R, K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(Nat.mul(Nms.n16(), 1n+n), Nat.max(ta, tb))), As.max.l(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))),
        hm))
  +hqy : Le(Rto.Out.top(qy), Nat.max(1n+n, Rto.Out.top(h))) =
    (%simple.next.true(x, n, hx) : Le(Rto.Out.top(qy), Nat.max(1n+_, Rto.Out.top(h)));
     %Rto.steps.top(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h) : Le(Rto.Out.top(qy), Nat.max(1n+u, _));
     simple.need.top(y, ok, u, st, hy))
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(qy)), Nat.mul(Nms.n16(), Nat.max(1n+n, Rto.Out.top(h))), R,
    Li.lin([Rto.Out.top(qy), Nat.max(1n+n, Rto.Out.top(h))], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (hqy, {==})),
    mul16.max.le(1n+n, Rto.Out.top(h), R,
      K.le.trans(Nat.mul(Nms.n16(), 1n+n), M, R, As.max.l(Nat.mul(Nms.n16(), 1n+n), Nat.max(ta, tb)), As.max.l(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))), hh))

def ins.if.seen.top16(+o: Nt.Test, +t: Sl.Tree, +l: Nat, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +ta: Nat, +tb: Nat,
  ha: @+q: Cd.Out -> Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(a, n, q))), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(q)))),
  hb: Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(b, n, r))), Nat.max(tb, Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{o, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), a, b}, n, r))),
    Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(ta, tb)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  +e = Sl.Exp.seen(t, Nt.Exp.loc{l})
  +u = Cd.Exp.next(e, True{}, n)
  +ok = Cd.Exp.ok2(e, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  +M = Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(ta, tb))
  +R = Nat.max(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))
  +hm : Le(Nat.mul(Nms.n16(), Rto.Out.top(m)), R) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(m)), Nat.max(tb, Nat.mul(Nms.n16(), Rto.Out.top(r))), R, hb,
      max.mono(tb, M, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
        K.le.trans(tb, Nat.max(ta, tb), M, As.max.r(ta, tb), As.max.r(Nat.mul(Nms.n16(), 2n+n), Nat.max(ta, tb))), K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
  +hh : Le(Nat.mul(Nms.n16(), Rto.Out.top(h)), R) =
    K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(h)), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(m))), R, ha(m),
      As.max.le(ta, Nat.mul(Nms.n16(), Rto.Out.top(m)), R,
        K.le.trans(ta, M, R, K.le.trans(ta, Nat.max(ta, tb), M, As.max.l(ta, tb), As.max.r(Nat.mul(Nms.n16(), 2n+n), Nat.max(ta, tb))), As.max.l(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))),
        hm))
  +hqy0 : Le(Rto.Out.top(qy), Nat.max(2n+n, Rto.Out.top(h))) =
    K.le.trans(Rto.Out.top(qy), Nat.max(1n+u, Rto.Out.top(st)), Nat.max(2n+n, Rto.Out.top(h)),
      simple.need.top(Sl.Exp.any(), ok, u, st, {==}),
      (%Equal.sym(Nat, Rto.Out.top(st), Rto.Out.top(h), Rto.steps.top(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(Nat.max(1n+u, _), Nat.max(2n+n, Rto.Out.top(h)));
       max.mono(1n+u, 2n+n, Rto.Out.top(h), Rto.Out.top(h), exp.next.le(e, True{}, n), K.le.refl(Rto.Out.top(h)))))
  +ho : Le(Rto.Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(2n+n, Rto.Out.top(h))) =
    K.le.trans(Rto.Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(1n+n, Rto.Out.top(qy)), Nat.max(2n+n, Rto.Out.top(h)),
      seen.need.top(t, l, n, qy),
      As.max.le(1n+n, Rto.Out.top(qy), Nat.max(2n+n, Rto.Out.top(h)),
        K.le.trans(1n+n, 2n+n, Nat.max(2n+n, Rto.Out.top(h)), K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), As.max.l(2n+n, Rto.Out.top(h))), hqy0))
  K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Exp.need(e, True{}, n, qy))), Nat.mul(Nms.n16(), Nat.max(2n+n, Rto.Out.top(h))), R,
    Li.lin([Rto.Out.top(Cd.Exp.need(e, True{}, n, qy)), Nat.max(2n+n, Rto.Out.top(h))], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (ho, {==})),
    mul16.max.le(2n+n, Rto.Out.top(h), R,
      K.le.trans(Nat.mul(Nms.n16(), 2n+n), M, R, As.max.l(Nat.mul(Nms.n16(), 2n+n), Nat.max(ta, tb)), As.max.l(M, Nat.mul(Nms.n16(), Rto.Out.top(r)))), hh))

def arm.ins.top16(only: Bool, +j: List<&2, Word(8n)>, +r0: Nat, +t: Sl.Tree, +l: Nat, +ch: Nt.Ins, +cm: Nt.Ins, +n: Nat, +r: Cd.Out, +th: Nat, +tm: Nat,
  hh: @+q: Cd.Out -> Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(ch, n, q))), Nat.max(th, Nat.mul(Nms.n16(), Rto.Out.top(q)))),
  hm: Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(cm, n, r))), Nat.max(tm, Nat.mul(Nms.n16(), Rto.Out.top(r))))) ->
  Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Sl.Arm.ins(only, j, r0, Sl.Exp.seen(t, Nt.Exp.loc{l}), ch, Sl.Ins.stuck(), cm), n, r))),
    Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm)), Nat.mul(Nms.n16(), Rto.Out.top(r)))):
  match only:
    case True{}: ins.if.seen.top16(Nt.Test.exact{j, r0}, t, l, ch, cm, n, r, th, tm, hh, hm)
    case False{}:
      h2 : @+q: Cd.Out -> Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, n, q))),
        Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), Nat.mul(Nms.n16(), Rto.Out.top(q)))) =
        +q => K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, n, q))),
          Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, 0n)), Nat.mul(Nms.n16(), Rto.Out.top(q))),
          Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), Nat.mul(Nms.n16(), Rto.Out.top(q))),
          ins.if.seen.top16(Nt.Test.count{j, r0}, t, l, ch, Sl.Ins.stuck(), n, q, th, 0n, hh,
            (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), n, q)), Rto.Out.top(q), ins.stuck.top(n, q)) : Le(Nat.mul(Nms.n16(), _), Nat.max(0n, Nat.mul(Nms.n16(), Rto.Out.top(q)))); As.max.r(0n, Nat.mul(Nms.n16(), Rto.Out.top(q))))),
          max.mono(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, 0n)), Nat.max(Nat.mul(Nms.n16(), 2n+n), th), Nat.mul(Nms.n16(), Rto.Out.top(q)), Nat.mul(Nms.n16(), Rto.Out.top(q)),
            max.mono(Nat.mul(Nms.n16(), 2n+n), Nat.mul(Nms.n16(), 2n+n), Nat.max(th, 0n), th, K.le.refl(Nat.mul(Nms.n16(), 2n+n)), As.max.le(th, 0n, th, K.le.refl(th), K.le.of_zero(th))), K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(q)))))
      +M = Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, n, r))),
        Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), tm)), Nat.mul(Nms.n16(), Rto.Out.top(r))),
        Nat.max(M, Nat.mul(Nms.n16(), Rto.Out.top(r))),
        ins.if.seen.top16(Nt.Test.ctor{j}, t, l, Nt.Ins.if{Nt.Test.count{j, r0}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, n, r, Nat.max(Nat.mul(Nms.n16(), 2n+n), th), tm, h2, hm),
        max.mono(Nat.max(Nat.mul(Nms.n16(), 2n+n), Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), tm)), M, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          As.max.le(Nat.mul(Nms.n16(), 2n+n), Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), tm), M, As.max.l(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm)),
            As.max.le(Nat.max(Nat.mul(Nms.n16(), 2n+n), th), tm, M,
              As.max.le(Nat.mul(Nms.n16(), 2n+n), th, M, As.max.l(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm)), K.le.trans(th, Nat.max(th, tm), M, As.max.l(th, tm), As.max.r(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm)))),
              K.le.trans(tm, Nat.max(th, tm), M, As.max.r(th, tm), As.max.r(Nat.mul(Nms.n16(), 2n+n), Nat.max(th, tm))))),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))

def both.if.w(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat, +wb: Nat,
  +hx: {Simple(x) == True{} : Bool},
  ha: Le(Nat.add(Rln.Out.w(Cd.Ins.code(a, m, Cd.Ins.code(b, m, r))), Blocks.w(bs1)), Nat.add(wa, Nat.add(Rln.Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs)))),
  hb: Le(Nat.add(Rln.Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs2)), Nat.add(wb, Nat.add(Rln.Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, b}, m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nms.n22(), Nat.add(wa, wb)), Nat.add(Rln.Out.w(r), Blocks.w(bs)))):
  +u = Cd.Exp.next(x, True{}, m)
  +ok = Cd.Exp.ok2(x, True{}, m)
  +m_out = Cd.Ins.code(b, m, r)
  +h_out = Cd.Ins.code(a, m, m_out)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  %Equal.sym(Cd.Out, Cd.Exp.need(x, True{}, m, qy), qy, simple.need.true(x, m, qy, hx)) :
    Le(Nat.add(Rln.Out.w(_), Blocks.w(bs2)), Nat.add(Nat.add(Nms.n22(), Nat.add(wa, wb)), Nat.add(Rln.Out.w(r), Blocks.w(bs))))
  Li.lin([Rln.Out.w(qy), Rln.Out.w(st), Rln.Out.w(h_out), Rln.Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), wa, wb, Rln.Out.w(r), Blocks.w(bs)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{9n}}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{5n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}, {==},
    (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
     (test.steps.w.le(o, Cd.Exp.ref(x, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
      (ha, (hb, {==})))))

def both.if.stuck.w(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat,
  +hx: {Simple(x) == True{} : Bool},
  ha: Le(Nat.add(Rln.Out.w(Cd.Ins.code(a, m, Cd.Ins.code(Sl.Ins.stuck(), m, r))), Blocks.w(bs2)), Nat.add(wa, Nat.add(Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Blocks.w(bs))))) ->
  Le(Nat.add(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nms.n28(), wa), Nat.add(Rln.Out.w(r), Blocks.w(bs)))):
  +m_out = Cd.Ins.code(Sl.Ins.stuck(), m, r)
  Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2), wa, Rln.Out.w(r), Blocks.w(bs)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==},
    (both.if.w(o, x, a, Sl.Ins.stuck(), m, r, bs, bs2, bs2, wa, 6n, hx, ha,
       Li.lin([Rln.Out.w(m_out), Blocks.w(bs2), Rln.Out.w(r)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}}],
         Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, (ins.stuck.w(m, r), {==}))), {==}))

def both.if.seen.w(+o: Nt.Test, +t: Sl.Tree, +l: Nat, +a: Nt.Ins, +b: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wa: Nat, +wb: Nat,
  ha: @+q: Cd.Out -> Le(Nat.add(Rln.Out.w(Cd.Ins.code(a, m, q)), Blocks.w(bs1)), Nat.add(wa, Nat.add(Rln.Out.w(q), Blocks.w(bs)))),
  hb: Le(Nat.add(Rln.Out.w(Cd.Ins.code(b, m, r)), Blocks.w(bs2)), Nat.add(wb, Nat.add(Rln.Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{o, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), a, b}, m, r)), Blocks.w(bs2)),
     Nat.add(Nat.add(Nat.add(Nms.n22(), Tree.w(t)), Nat.add(wa, wb)), Nat.add(Rln.Out.w(r), Blocks.w(bs)))):
  +e = Sl.Exp.seen(t, Nt.Exp.loc{l})
  +u = Cd.Exp.next(e, True{}, m)
  +ok = Cd.Exp.ok2(e, True{}, m)
  +m_out = Cd.Ins.code(b, m, r)
  +h_out = Cd.Ins.code(a, m, m_out)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(e, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
  +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
  Li.lin([Rln.Out.w(Cd.Exp.need(e, True{}, m, qy)), Tree.w(t), Rln.Out.w(qy), Rln.Out.w(st), Rln.Out.w(h_out), Rln.Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), wa, wb, Rln.Out.w(r), Blocks.w(bs)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{3n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{11n}}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{7n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{11n}}}, {==},
    (seen.need.w(t, l, m, qy),
     (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
      (test.steps.w.le(o, Cd.Exp.ref(e, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
       (ha(m_out), (hb, {==}))))))

def both.arm.ins.w(only: Bool, +j: List<&2, Word(8n)>, +nr: Nat, +t: Sl.Tree, +l: Nat, +ch: Nt.Ins, +cm: Nt.Ins, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +bs2: List<&2, Fl.Block>, +wh: Nat, +wm: Nat,
  hh: @+q: Cd.Out -> Le(Nat.add(Rln.Out.w(Cd.Ins.code(ch, m, q)), Blocks.w(bs1)), Nat.add(wh, Nat.add(Rln.Out.w(q), Blocks.w(bs)))),
  hm: Le(Nat.add(Rln.Out.w(Cd.Ins.code(cm, m, r)), Blocks.w(bs2)), Nat.add(wm, Nat.add(Rln.Out.w(r), Blocks.w(bs1))))) ->
  Le(Nat.add(Rln.Out.w(Cd.Ins.code(Sl.Arm.ins(only, j, nr, Sl.Exp.seen(t, Nt.Exp.loc{l}), ch, Sl.Ins.stuck(), cm), m, r)), Blocks.w(bs2)),
     Nat.add(Nat.add(Nat.add(Nms.n50(), Nat.add(Tree.w(t), Tree.w(t))), Nat.add(wh, wm)), Nat.add(Rln.Out.w(r), Blocks.w(bs)))):
  match only:
    case True{}:
      Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.exact{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}, m, r)), Blocks.w(bs2), Tree.w(t), wh, wm, Rln.Out.w(r), Blocks.w(bs)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n50()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==},
        (both.if.seen.w(Nt.Test.exact{j, nr}, t, l, ch, cm, m, r, bs, bs1, bs2, wh, wm, hh, hm), {==}))
    case False{}:
      h2 : @+q: Cd.Out -> Le(Nat.add(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, m, q)), Blocks.w(bs1)),
                             Nat.add(Nat.add(Nat.add(Nms.n28(), Tree.w(t)), wh), Nat.add(Rln.Out.w(q), Blocks.w(bs)))) =
        +q =>
          Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, m, q)), Blocks.w(bs1), Tree.w(t), wh, Rln.Out.w(q), Blocks.w(bs)],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, {==},
            (both.if.seen.w(Nt.Test.count{j, nr}, t, l, ch, Sl.Ins.stuck(), m, q, bs, bs1, bs1, wh, 6n, hh,
               Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.stuck(), m, q)), Blocks.w(bs1), Rln.Out.w(q)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{2n}}}],
                 Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, (ins.stuck.w(m, q), {==}))), {==}))
      Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, m, r)), Blocks.w(bs2), Tree.w(t), wh, wm, Rln.Out.w(r), Blocks.w(bs)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n50()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==},
        (both.if.seen.w(Nt.Test.ctor{j}, t, l, Nt.Ins.if{Nt.Test.count{j, nr}, Sl.Exp.seen(t, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, m, r, bs, bs1, bs2, Nat.add(Nat.add(Nms.n28(), Tree.w(t)), wh), wm, h2, hm), {==}))

# Unified Mode split, test (data/rfl), mat, more
# ----------------------------------------------

def mode.split.if(md: Mode, st: Bool, +q: Bool, +x: Fl.Atom, +c0: Fl.Code, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hsub: @+q0: Cd.Out -> Mode.Bound(md, Fa.Flat{c0, bs2, u2}, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv), ke, 1n+m, q0, bs, csub),
  +hcost: Le(Nat.add(Mode.pick(md, Nms.n71(), Nms.n51()), csub), cost)) ->
  Mode.Bound(md, Fa.Flat{Fa.Split.code.if(st, q, x, c0), bs2, u2}, senv, ke, m, r, bs, cost):
  match md st hsub hcost:
    case Mode.top{} True{} hsub0 hc:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +ta = Nat.add(Nat.mul(Nms.n16(), 1n+m), Nat.add(csub, Nms.n64()))
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +h_if : Le(Nat.mul(Nms.n16(), Rto.Out.top(o_if)), Nat.max(Nat.add(Nat.mul(Nms.n16(), 1n+m), Nat.add(csub, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))) =
        K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(o_if)), Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n)), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(r))),
          ins.if.simple.top16(Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), 1n+m, r, ta, 0n, {==}, {==},
            hsub0, (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r)), Rto.Out.top(r), ins.stuck.top(1n+m, r)) : Le(Nat.mul(Nms.n16(), _), Nat.max(0n, Nat.mul(Nms.n16(), Rto.Out.top(r)))); As.max.r(0n, Nat.mul(Nms.n16(), Rto.Out.top(r))))),
          max.mono(Nat.max(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n)), ta, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
            As.max.le(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n), ta,
              Li.lin([m, csub], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
              As.max.le(ta, 0n, ta, K.le.refl(ta), K.le.of_zero(ta))), K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
      +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), 0n, c => Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c, Sl.Ins.stuck()}})
      self.top.step(Fl.Code.pair{q, x, c0}, senv, ke, m, r, 1n, 1n, Rto.Out.top(o_if), csub, cost,
        (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), Nt.Ins.let{ex, if_ins}, eg) : Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(1n+m, Rto.Out.top(o_if)));
         simple.put.top(ex, m, m, o_if, hex)), h_if,
        Li.lin([cost], Nil{}, Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n64()}}, {==}, {==}),
        Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n71()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hc, {==})))
    case Mode.top{} False{} hsub0 hc:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +ta = Nat.add(Nat.mul(Nms.n16(), 1n+m), Nat.add(csub, Nms.n64()))
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +h_if : Le(Nat.mul(Nms.n16(), Rto.Out.top(o_if)), Nat.max(Nat.add(Nat.mul(Nms.n16(), 1n+m), Nat.add(csub, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r)))) =
        K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(o_if)), Nat.max(Nat.max(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n)), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(ta, Nat.mul(Nms.n16(), Rto.Out.top(r))),
          ins.if.simple.top16(Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), 1n+m, r, ta, 0n, {==}, {==},
            hsub0, (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r)), Rto.Out.top(r), ins.stuck.top(1n+m, r)) : Le(Nat.mul(Nms.n16(), _), Nat.max(0n, Nat.mul(Nms.n16(), Rto.Out.top(r)))); As.max.r(0n, Nat.mul(Nms.n16(), Rto.Out.top(r))))),
          max.mono(Nat.max(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n)), ta, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
            As.max.le(Nat.mul(Nms.n16(), 2n+m), Nat.max(ta, 0n), ta,
              Li.lin([m, csub], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
              As.max.le(ta, 0n, ta, K.le.refl(ta), K.le.of_zero(ta))), K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
      +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Split.room(), c => Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c, Sl.Ins.stuck()}))
      self.top.step(Fl.Code.split{q, x, c0}, senv, ke, m, r, 1n, 1n, Rto.Out.top(o_if), csub, cost,
        (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), Sl.Ins.pair(ex, if_ins), eg) : Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(1n+m, Rto.Out.top(o_if)));
         ins.fix1.top(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), if_ins, m, r, hex, hex)), h_if,
        Li.lin([cost], Nil{}, Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n64()}}, {==}, {==}),
        Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n71()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hc, {==})))
    case Mode.both{} True{} hsub0 +hc:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +hb0 = hsub0(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r))
      +hrw = both.w(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, hb0)
      +hrt = both.top(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, hb0)
      +hif_w = both.if.stuck.w(Sl.Test.first(q), Nt.Exp.loc{m}, sub_ins, 1n+m, r, bs, bs2, Nat.mul(4n, csub), {==}, hrw)
      +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), 0n, c3 => Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c3, Sl.Ins.stuck()}})
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c0}, senv, ke, m)), Nt.Ins.let{ex, if_ins}, eg) :
          Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Exp.put(ex, m, m, o_if)), Rln.Out.w(o_if), Blocks.w(bs2), csub, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==},
          (simple.put.w(ex, m, m, o_if, hex), (hif_w, (hc, {==}))))),
       K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(csub, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), hrt,
         max.mono(Nat.add(csub, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
           Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hc, {==})),
           K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs))))))
    case Mode.both{} False{} hsub0 +hc:
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))
      +if_ins : Nt.Ins = Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +hb0 = hsub0(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r))
      +hrw = both.w(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, hb0)
      +hrt = both.top(Fa.Flat{c0, bs2, u2}, se2, ke, 1n+m, Cd.Ins.code(Sl.Ins.stuck(), 1n+m, r), bs, csub, hb0)
      +hif_w = both.if.stuck.w(Sl.Test.first(q), Nt.Exp.loc{m}, sub_ins, 1n+m, r, bs, bs2, Nat.mul(4n, csub), {==}, hrw)
      +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Split.room(), c3 => Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{m}, Sl.Exp.any(), c3, Sl.Ins.stuck()}))
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.split{q, x, c0}, senv, ke, m)), Sl.Ins.pair(ex, if_ins), eg) :
          Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.pair(ex, if_ins), m, r)), Rln.Out.w(o_if), Blocks.w(bs2), csub, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==},
          (ins.fix1.w(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), if_ins, m, r, hex, hex), (hif_w, (hc, {==}))))),
       K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(csub, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), hrt,
         max.mono(Nat.add(csub, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
           Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n51()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hc, {==})),
           K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs))))))

def mode.test.if(md: Mode, ok: Bool, +bs: List<&2, Fl.Block>, +u: Nat, r1: Unit -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat, hc2: Le(2n, cost), hle: Le(csub, cost),
  h1: Mode.Bound(md, r1(Unit{}), senv, ke, m, r, bs, csub)) ->
  Mode.Bound(md, Fa.Flat.if(ok, r1, z => Fa.Flat.stuck(bs, u)), senv, ke, m, r, bs, cost):
  match ok:
    case True{}: mode.up(md, r1(Unit{}), senv, ke, m, r, bs, csub, cost, h1, hle)
    case False{}: mode.stuck(md, senv, ke, m, r, bs, u, cost, hc2)

def mode.test.body(md: Mode, +i: Nat, f: Fl.Code -> Fl.Code, +tst: Nt.Test, +c0: Fl.Code, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hge: Le(Nat.add(13n, csub), cost), hle: Le(csub, cost),
  heq: {Bwk.Gen.c(Sl.Code.gen(f(c0), senv, ke, m)) == Nt.Ins.if{tst, Sl.Atom.exp(senv, Fl.Atom.loc{i}), Sl.Exp.any(), Bwk.Gen.c(Sl.Code.gen(c0, senv, ke, m)), Sl.Ins.stuck()} : Nt.Ins},
  h1: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c0, bs2, u2}, senv, ke, m, q, bs, csub)) ->
  Mode.Bound(md, Fa.Flat{f(c0), bs2, u2}, senv, ke, m, r, bs, cost):
  match md h1:
    case Mode.top{} h1t:
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{i})
      +hex = atom.simple(senv, Fl.Atom.loc{i}, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, senv, ke, m))
      +ta = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(csub, Nms.n64()))
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64()))
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(f(c0), senv, ke, m)), Nt.Ins.if{tst, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, heq) :
        Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{tst, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r))),
        Nat.max(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(ta, 0n)), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
        ins.if.simple.top16(tst, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck(), m, r, ta, 0n, hex, {==}, h1t,
          (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Rto.Out.top(r), ins.stuck.top(m, r)) : Le(Nat.mul(Nms.n16(), _), Nat.max(0n, Nat.mul(Nms.n16(), Rto.Out.top(r)))); As.max.r(0n, Nat.mul(Nms.n16(), Rto.Out.top(r))))),
        max.mono(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(ta, 0n)), T, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          As.max.le(Nat.mul(Nms.n16(), 1n+m), Nat.max(ta, 0n), T,
            Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
            As.max.le(ta, 0n, T, Li.lin([m, csub, cost], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hle, {==})), K.le.of_zero(T))),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
    case Mode.both{} h1b:
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{i})
      +hex = atom.simple(senv, Fl.Atom.loc{i}, hs)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, senv, ke, m))
      +hb0 = h1b(Cd.Ins.code(Sl.Ins.stuck(), m, r))
      +hw0 = both.w(Fa.Flat{c0, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs, csub, hb0)
      +ht0 = both.top(Fa.Flat{c0, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs, csub, hb0)
      +hif = both.if.stuck.w(tst, ex, sub_ins, m, r, bs, bs2, Nat.mul(4n, csub), hex, hw0)
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(f(c0), senv, ke, m)), Nt.Ins.if{tst, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, heq) :
          Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{tst, ex, Sl.Exp.any(), sub_ins, Sl.Ins.stuck()}, m, r)), Blocks.w(bs2), csub, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, {==}, (hif, (hge, {==})))),
       K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs2)), Nat.max(Nat.add(csub, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), Nat.max(Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs))), ht0,
         max.mono(Nat.add(csub, Nms.n5256()), Nat.add(cost, Nms.n5256()), Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.mul(Nms.n16(), Blocks.top0(bs)),
           Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}, {==}, (hle, {==})),
           K.le.refl(Nat.mul(Nms.n16(), Blocks.top0(bs))))))

def mode.test.loc(+md: Mode, +i: Nat, rf: Fa.Flat, f: Fl.Code -> Fl.Code, +tst: Nt.Test,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hge: Le(Nat.add(13n, csub), cost), +hle: Le(csub, cost),
  heq0: @+c0: Fl.Code -> {Bwk.Gen.c(Sl.Code.gen(f(c0), senv, ke, m)) == Nt.Ins.if{tst, Sl.Atom.exp(senv, Fl.Atom.loc{i}), Sl.Exp.any(), Bwk.Gen.c(Sl.Code.gen(c0, senv, ke, m)), Sl.Ins.stuck()} : Nt.Ins},
  h1: @+q: Cd.Out -> Mode.Bound(md, rf, senv, ke, m, q, bs, csub)) ->
  Mode.Bound(md, Fa.Flat.with(rf, f), senv, ke, m, r, bs, cost):
  match rf h1:
    case Fa.Flat{+c, +bs2, +u2} hb:
      Bwk.code.with.elim(
        fc => (@+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c, bs2, u2}, senv, ke, m, q, bs, csub)) ->
              Mode.Bound(md, Fa.Flat{fc, bs2, u2}, senv, ke, m, r, bs, cost),
        c, f,
        ec => h1a => mode.stuck.from(md, senv, ke, m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec : Mode.Bound(md, Fa.Flat{_, bs2, u2}, senv, ke, m, r, bs, csub); h1a(r)), hle),
        +c0 => ec => h1a => mode.test.body(md, i, f, tst, c0, bs2, u2, senv, ke, m, r, bs, csub, cost, hs, hge, hle, heq0(c0),
          +q => (%ec : Mode.Bound(md, Fa.Flat{_, bs2, u2}, senv, ke, m, q, bs, csub); h1a(q))))(hb)

def mode.test.go(+md: Mode, x: Fl.Atom, ok: Fl.Val -> Bool, +bs: List<&2, Fl.Block>, +u: Nat,
  r1: Unit -> Fa.Flat, f: Fl.Code -> Fl.Code, +tst: Nt.Test,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +csub: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +hge: Le(Nat.add(13n, csub), cost),
  heq: @+c0: Fl.Code -> {Bwk.Gen.c(Sl.Code.gen(f(c0), senv, ke, m)) == Nt.Ins.if{tst, Sl.Atom.exp(senv, x), Sl.Exp.any(), Bwk.Gen.c(Sl.Code.gen(c0, senv, ke, m)), Sl.Ins.stuck()} : Nt.Ins},
  h1: @+q: Cd.Out -> Mode.Bound(md, r1(Unit{}), senv, ke, m, q, bs, csub)) ->
  Mode.Bound(md, Fa.Flat.test(x, ok, bs, u, r1, f), senv, ke, m, r, bs, cost):
  match x heq:
    case Fl.Atom.imm{+v} _:
      mode.test.if(md, ok(v), bs, u, r1, senv, ke, m, r, csub, cost,
        Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{2n}, Li.Ex.v{1n}, {==}, (hge, {==})),
        Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (hge, {==})), h1(r))
    case Fl.Atom.loc{+i} heq0:
      +hle : Le(csub, cost) = Li.lin([csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (hge, {==}))
      mode.test.loc(md, i, r1(Unit{}), f, tst, senv, ke, m, r, bs, csub, cost, hs, hge, hle, heq0, h1)

def mode.mat.body(md: Mode, +x: Fl.Atom, +j: List<&2, Word(8n)>, +c1: Fl.Code, +c2: Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hge: Le(Nat.add(Nms.n25(), Nat.add(ch, cm)), cost), hch: Le(ch, cost), hcm: Le(cm, cost),
  h1f: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, senv, ke, m, q, bs, ch),
  h2f: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c2, bs2, u2}, senv, ke, m, q, bs1, cm)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.mat{x, j, c1, c2}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md h1f h2f:
    case Mode.top{} h1t h2t:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Bwk.Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Bwk.Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +inner : Nt.Ins = Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), c2i, Sl.Ins.stuck()}
      +th = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(ch, Nms.n64()))
      +tm = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cm, Nms.n64()))
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64()))
      +hinner : Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(inner, m, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n)), Nat.mul(Nms.n16(), Rto.Out.top(r)))) =
        ins.if.simple.top16(Nt.Test.is_lab{}, ex, Sl.Exp.any(), c2i, Sl.Ins.stuck(), m, r, tm, 0n, hex, {==}, h2t,
          (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), m, r)), Rto.Out.top(r), ins.stuck.top(m, r)) : Le(Nat.mul(Nms.n16(), _), Nat.max(0n, Nat.mul(Nms.n16(), Rto.Out.top(r)))); As.max.r(0n, Nat.mul(Nms.n16(), Rto.Out.top(r)))))
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.mat{x, j, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner},
         Bwk.gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), a, Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), b, Sl.Ins.stuck()}})) :
        Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner}, m, r))),
        Nat.max(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(th, Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n)))), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
        ins.if.simple.top16(Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner, m, r, th, Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n)), hex, {==}, h1t, hinner),
        max.mono(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(th, Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n)))), T, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          As.max.le(Nat.mul(Nms.n16(), 1n+m), Nat.max(th, Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n))), T,
            Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
            As.max.le(th, Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n)), T,
              Li.lin([m, ch, cost], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hch, {==})),
              As.max.le(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, 0n), T,
                Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
                As.max.le(tm, 0n, T, Li.lin([m, cm, cost], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hcm, {==})), K.le.of_zero(T))))),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
    case Mode.both{} h1b h2b:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Bwk.Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Bwk.Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +inner : Nt.Ins = Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), c2i, Sl.Ins.stuck()}
      +hb1 = h1b(Cd.Ins.code(inner, m, r))
      +hw1 = both.w(Fa.Flat{c1, bs1, u1}, senv, ke, m, Cd.Ins.code(inner, m, r), bs, ch, hb1)
      +ht1 = both.top(Fa.Flat{c1, bs1, u1}, senv, ke, m, Cd.Ins.code(inner, m, r), bs, ch, hb1)
      +hb2 = h2b(Cd.Ins.code(Sl.Ins.stuck(), m, r))
      +hw2 = both.w(Fa.Flat{c2, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs1, cm, hb2)
      +ht2 = both.top(Fa.Flat{c2, bs2, u2}, senv, ke, m, Cd.Ins.code(Sl.Ins.stuck(), m, r), bs1, cm, hb2)
      +hinner = both.if.stuck.w(Nt.Test.is_lab{}, ex, c2i, m, r, bs1, bs2, Nat.mul(4n, cm), hex, hw2)
      +houter = both.if.w(Nt.Test.lab{j}, ex, c1i, inner, m, r, bs, bs1, bs2, Nat.mul(4n, ch), Nat.add(Nms.n28(), Nat.mul(4n, cm)), hex, hw1, hinner)
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.mat{x, j, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner},
          Bwk.gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), a, Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), b, Sl.Ins.stuck()}})) :
         Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), c1i, inner}, m, r)), Blocks.w(bs2), ch, cm, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nms.n28()}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (houter, (hge, {==})))),
       both.or.top(bs, bs1, bs2, ch, cm, cost, ht1, ht2, hch, hcm))

def mode.mat.both(+md: Mode, +x: Fl.Atom, +j: List<&2, Word(8n)>, rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm),
  +hge: Le(Nat.add(Nms.n25(), Nat.add(ch, cm)), cost)) ->
  Mode.Bound(md, Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{x, j, c1, c2}), senv, ke, m, r, bs, cost):
  +hsum : Le(Nat.add(ch, cm), cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hge, {==}))
  +hch : Le(ch, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  mode.flat.or(md, rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{x, j, c1, c2}, senv, m, senv, m, senv, ke, m, r, bs, ch, cm, cost, hh, hm, hsum,
    +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => _ => _ => h1f => h2f =>
      mode.mat.body(md, x, j, c1, c2, senv, ke, m, r, bs, bs1, u1, bs2, u2, ch, cm, cost, hs, hge, hch, hcm, h1f, h2f))

def mode.mat.cls(+md: Mode, c: Bwk.SymClass, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.mat(Fa.Sym.at(Bwk.SymClass.s(c)), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(Bwk.SymClass.s(c)), j, c1, c2})),
    senv, ke, m, r, bs, By.Mat.cost(Bwk.SymClass.k(c), Mode.r(md), Mode.o(md), late, ch, cm)):
  match c:
    case Bwk.SymClass.lab{+j0}:
      mode.if2(md, Sd.Name.is_eq(j0, j), rh, z => rm(bs, u), senv, ke, m, r, bs, ch, cm, hh(r), hm(bs, u, r))
    case Bwk.SymClass.at{+w, +loc, _}:
      +cost = Nat.add(Nms.n25(), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nat.mul(2n, w), Nat.add(ch, cm))))
      mode.mat.both(md, Fl.Atom.loc{loc}, j, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), w, ch, cm], Nil{},
          Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}},
          Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, {==}))
    case Bwk.SymClass.list{_, _, +loc, _, _, _, _}:
      +cost = Nat.add(Nms.n25(), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nat.mul(2n, 1n+Mode.r(md)), Nat.add(ch, cm))))
      mode.mat.both(md, Fl.Atom.loc{loc}, j, rh, rm, senv, ke, m, r, bs, ch, cm, cost, hs, hh, hm,
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), Mode.r(md), ch, cm], Nil{},
          Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}},
          Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, {==}))
    case Bwk.SymClass.nil{}:
      mode.stuck(md, senv, ke, m, r, bs, u, Nat.add(Nms.n25(), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nms.n16(), Nat.add(ch, cm)))),
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), ch, cm], Nil{}, Li.Ex.k{2n},
          Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==}))
    case Bwk.SymClass.imm{+v}:
      +cost = Nat.add(Nms.n25(), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nms.n16(), Nat.add(ch, cm))))
      Bwk.flat.mat.imm.elim(rf => Mode.Bound(md, rf, senv, ke, m, r, bs, cost), v, j, bs, u, rh, z => rm(bs, u),
        z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fl.Atom.imm{v}, j, c1, c2}),
        +j0 => mode.if2.up(md, Sd.Name.is_eq(j0, j), rh, z => rm(bs, u), senv, ke, m, r, bs, ch, cm, cost, hh(r), hm(bs, u, r),
          Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), ch, cm], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==}),
          Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), ch, cm], Nil{}, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==})),
        mode.stuck(md, senv, ke, m, r, bs, u, cost,
          Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), ch, cm], Nil{}, Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==})))

def mode.mat.eq(md: Mode, +kv: By.Know, +s: Fa.Sym, e: Bwk.SymEq(kv, s), +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})),
    senv, ke, m, r, bs, By.Mat.cost(kv, Mode.r(md), Mode.o(md), late, ch, cm)):
  match e:
    case Tuple{+c, Tuple{ek, es}}:
      %Equal.sym(By.Know, kv, Bwk.SymClass.k(c), ek) : Mode.Bound(md, Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(_, Mode.r(md), Mode.o(md), late, ch, cm))
      %Equal.sym(Fa.Sym, s, Bwk.SymClass.s(c), es) : Mode.Bound(md, Fa.Flat.mat(Fa.Sym.at(_), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(_), j, c1, c2})), senv, ke, m, r, bs, By.Mat.cost(Bwk.SymClass.k(c), Mode.r(md), Mode.o(md), late, ch, cm))
      mode.mat.cls(md, c, j, bs, u, late, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def mode.mat(md: Mode, +kv: By.Know, +s: Fa.Sym, +j: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +u: Nat, +late: Bool,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hmatch: Bwk.SymMatch(kv, s),
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.mat{Fa.Sym.at(s), j, c1, c2})),
    senv, ke, m, r, bs, By.Mat.cost(kv, Mode.r(md), Mode.o(md), late, ch, cm)):
  mode.mat.eq(md, kv, s, Bwk.sym.classify(kv, s, hmatch), j, bs, u, late, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def mode.more.body(md: Mode, +x: Fl.Atom, +c1: Fl.Code, +c2: Fl.Code,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hge: Le(Nat.add(13n, Nat.add(ch, cm)), cost), hch: Le(ch, cost), hcm: Le(cm, cost),
  h1f: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c1, bs1, u1}, senv, ke, m, q, bs, ch),
  h2f: @+q: Cd.Out -> Mode.Bound(md, Fa.Flat{c2, bs2, u2}, senv, ke, m, q, bs1, cm)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.more{x, c1, c2}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md h1f h2f:
    case Mode.top{} h1t h2t:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Bwk.Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Bwk.Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +th = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(ch, Nms.n64()))
      +tm = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cm, Nms.n64()))
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64()))
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.more{x, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i},
         Bwk.gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), b, a})) :
        Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i}, m, r))),
        Nat.max(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, th)), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
        ins.if.simple.top16(Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i, m, r, tm, th, hex, {==}, h2t, h1t(r)),
        max.mono(Nat.max(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, th)), T, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          As.max.le(Nat.mul(Nms.n16(), 1n+m), Nat.max(tm, th), T,
            Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
            As.max.le(tm, th, T,
              Li.lin([m, cm, cost], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hcm, {==})),
              Li.lin([m, ch, cost], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n64()}}}, {==}, (hch, {==})))),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
    case Mode.both{} h1b h2b:
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +c1i = Bwk.Gen.c(Sl.Code.gen(c1, senv, ke, m))
      +c2i = Bwk.Gen.c(Sl.Code.gen(c2, senv, ke, m))
      +u = Cd.Exp.next(ex, True{}, m)
      +ok = Cd.Exp.ok2(ex, True{}, m)
      +m_out = Cd.Ins.code(c1i, m, r)
      +h_out = Cd.Ins.code(c2i, m, m_out)
      +st = Cd.Steps.put(Cd.Test.steps(Nt.Test.nil{}, Cd.Exp.ref(ex, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out)
      +qy = Cd.Exp.need(Sl.Exp.any(), ok, u, st)
      +hb1 = h1b(r)
      +hw1 = both.w(Fa.Flat{c1, bs1, u1}, senv, ke, m, r, bs, ch, hb1)
      +ht1 = both.top(Fa.Flat{c1, bs1, u1}, senv, ke, m, r, bs, ch, hb1)
      +hb2 = h2b(m_out)
      +hw2 = both.w(Fa.Flat{c2, bs2, u2}, senv, ke, m, m_out, bs1, cm, hb2)
      +ht2 = both.top(Fa.Flat{c2, bs2, u2}, senv, ke, m, m_out, bs1, cm, hb2)
      +hif : Le(Nat.add(Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i}, m, r)), Blocks.w(bs2)),
                Nat.add(Nat.add(Nms.n22(), Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.add(Rln.Out.w(r), Blocks.w(bs)))) =
        (%Equal.sym(Cd.Out, Cd.Exp.need(ex, True{}, m, qy), qy, simple.need.true(ex, m, qy, hex)) :
          Le(Nat.add(Rln.Out.w(_), Blocks.w(bs2)), Nat.add(Nat.add(Nms.n22(), Nat.add(Nat.mul(4n, ch), Nat.mul(4n, cm))), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
         Li.lin([Rln.Out.w(qy), Rln.Out.w(st), Rln.Out.w(h_out), Rln.Out.w(m_out), Blocks.w(bs2), Blocks.w(bs1), ch, cm, Rln.Out.w(r), Blocks.w(bs)],
           [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}},
            Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{2n}}},
            Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}},
            Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}],
           Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.mul{4n, Li.Ex.v{7n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}, {==},
           (simple.need.w(Sl.Exp.any(), ok, u, st, {==}),
            (test.steps.w.le(Nt.Test.nil{}, Cd.Exp.ref(ex, True{}, m), Cd.Exp.ref(Sl.Exp.any(), ok, u), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out),
             (hw2, (hw1, {==}))))))
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.more{x, c1, c2}, senv, ke, m)), Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i},
          Bwk.gen.or.c(Sl.Code.gen(c1, senv, ke, m), Sl.Code.gen(c2, senv, ke, m), a => b => Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), b, a})) :
         Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Ins.code(Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), c2i, c1i}, m, r)), Blocks.w(bs2), ch, cm, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, (hif, (hge, {==})))),
       both.or.top(bs, bs1, bs2, ch, cm, cost, ht1, ht2, hch, hcm))

def mode.more.both(+md: Mode, +x: Fl.Atom, rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +ch: Nat, +cm: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm),
  +hge: Le(Nat.add(13n, Nat.add(ch, cm)), cost)) ->
  Mode.Bound(md, Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{x, c1, c2}), senv, ke, m, r, bs, cost):
  +hsum : Le(Nat.add(ch, cm), cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hge, {==}))
  +hch : Le(ch, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  +hcm : Le(cm, cost) = Li.lin([ch, cm, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hsum, {==}))
  mode.flat.or(md, rh(Unit{}), rm, c1 => c2 => Fl.Code.more{x, c1, c2}, senv, m, senv, m, senv, ke, m, r, bs, ch, cm, cost, hh, hm, hsum,
    +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => _ => _ => h1f => h2f =>
      mode.more.body(md, x, c1, c2, senv, ke, m, r, bs, bs1, u1, bs2, u2, ch, cm, cost, hs, hge, hch, hcm, h1f, h2f))

def mode.more.cls(+md: Mode, c: Bwk.SymClass, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.more(Bwk.SymClass.s(c), rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(Bwk.SymClass.s(c)), c1, c2})),
    senv, ke, m, r, bs, By.More.cost(Bwk.SymClass.k(c), Mode.r(md), ch, cm)):
  match c:
    case Bwk.SymClass.list{_, _, _, _, _, _, _}: hh(r)
    case Bwk.SymClass.nil{}: hm(bs, u, r)
    case Bwk.SymClass.at{+w, +loc, _}:
      mode.more.both(md, Fl.Atom.loc{loc}, rh, rm, senv, ke, m, r, bs, ch, cm, Nat.add(13n, Nat.add(w, Nat.add(ch, cm))), hs, hh, hm,
        Li.lin([w, ch, cm], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==}))
    case Bwk.SymClass.lab{+j0}:
      mode.more.both(md, Fl.Atom.imm{Fl.Val.lab{j0}}, rh, rm, senv, ke, m, r, bs, ch, cm, Nat.add(13n, Nat.add(8n, Nat.add(ch, cm))), hs, hh, hm,
        Li.lin([ch, cm], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}))
    case Bwk.SymClass.imm{+v}:
      +cost = Nat.add(13n, Nat.add(8n, Nat.add(ch, cm)))
      +hge : Le(Nat.add(13n, Nat.add(ch, cm)), cost) =
        Li.lin([ch, cm], Nil{}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==})
      Bwk.flat.more.imm.elim(
        rf => @rma: (List<&2, Fl.Block> -> Nat -> Fa.Flat) -> {rma == rm : List<&2, Fl.Block> -> Nat -> Fa.Flat} ->
              (@+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch)) ->
              (@+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rma(bs2, u2), senv, ke, m, q, bs2, cm)) ->
              Mode.Bound(md, rf, senv, ke, m, r, bs, cost),
        v, rh, z => rm(bs, u),
        v0 => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fl.Atom.imm{v0}, c1, c2}),
        rma => erma => hha => hma =>
          (%erma : Mode.Bound(md, _(bs, u), senv, ke, m, r, bs, cost);
           mode.up(md, rma(bs, u), senv, ke, m, r, bs, cm, cost, hma(bs, u, r),
             Li.lin([ch, cm], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}))),
        +v0 => rma => erma => hha => hma =>
          (%erma : Mode.Bound(md, Fa.Flat.or(rh(Unit{}), _, c1 => c2 => Fl.Code.more{Fl.Atom.imm{v0}, c1, c2}), senv, ke, m, r, bs, cost);
           mode.more.both(md, Fl.Atom.imm{v0}, rh, rma, senv, ke, m, r, bs, ch, cm, cost, hs, hha, hma, hge)))(rm, {==}, hh, hm)

def mode.more.eq(md: Mode, +kv: By.Know, +s: Fa.Sym, e: Bwk.SymEq(kv, s), +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})),
    senv, ke, m, r, bs, By.More.cost(kv, Mode.r(md), ch, cm)):
  match e:
    case Tuple{+c, Tuple{ek, es}}:
      %Equal.sym(By.Know, kv, Bwk.SymClass.k(c), ek) : Mode.Bound(md, Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})), senv, ke, m, r, bs, By.More.cost(_, Mode.r(md), ch, cm))
      %Equal.sym(Fa.Sym, s, Bwk.SymClass.s(c), es) : Mode.Bound(md, Fa.Flat.more(_, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(_), c1, c2})), senv, ke, m, r, bs, By.More.cost(Bwk.SymClass.k(c), Mode.r(md), ch, cm))
      mode.more.cls(md, c, bs, u, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

def mode.more(md: Mode, +kv: By.Know, +s: Fa.Sym, +bs: List<&2, Fl.Block>, +u: Nat,
  rh: Unit -> Fa.Flat, rm: List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +ch: Nat, +cm: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  hmatch: Bwk.SymMatch(kv, s),
  hh: @+q: Cd.Out -> Mode.Bound(md, rh(Unit{}), senv, ke, m, q, bs, ch),
  hm: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+q: Cd.Out -> Mode.Bound(md, rm(bs2, u2), senv, ke, m, q, bs2, cm)) ->
  Mode.Bound(md, Fa.Flat.more(s, rh, z => rm(bs, u), z => Fa.Flat.or(rh(Unit{}), rm, c1 => c2 => Fl.Code.more{Fa.Sym.at(s), c1, c2})),
    senv, ke, m, r, bs, By.More.cost(kv, Mode.r(md), ch, cm)):
  mode.more.eq(md, kv, s, Bwk.sym.classify(kv, s, hmatch), bs, u, rh, rm, senv, ke, m, r, ch, cm, hs, hh, hm)

# Unified Arm.gen
# ---------------

def arm.gen.node.c(s: Sl.Fields, +nr: Nat, +j: List<&2, Word(8n)>, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code) ->
  {Bwk.Gen.c(Sl.Arm.gen(s, Sl.Tree.node{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))) ==
   Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), Bwk.Gen.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m))}} : Nt.Ins}:
  match s:
    case Sl.Fields.load{}:
      Bwk.gen.with.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m), 0n, c => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), c}})
    case Sl.Fields.let{}:
      Bwk.gen.with.c(Sl.Code.gen(c1, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], senv1), ke, 3n+m), 0n, c => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), c}})

def arm.gen.leaf.c(s: Sl.Fields, +nr: Nat, +j: List<&2, Word(8n)>, +m: Nat, +senv1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code) ->
  {Bwk.Gen.c(Sl.Arm.gen(s, Sl.Tree.leaf{}, nr, j, Nt.Exp.loc{m}, 1n+m, senv1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))) ==
   Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], Bwk.Gen.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m))} : Nt.Ins}:
  match s:
    case Sl.Fields.load{}:
      Bwk.gen.with.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], c})
    case Sl.Fields.let{}:
      Bwk.gen.with.c(Sl.Code.gen(c1, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+m}), ke, 2n+m), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], c})

def Mode.ArmOut(md: Mode, +ins: Nt.Ins, +m: Nat, +q: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +fc: Nat, +ch: Nat) -> Data:
  match md:
    case Mode.top{}:
      Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(ins, 1n+m, q))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(Nat.add(Nms.n48(), Nat.add(fc, ch)), Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(q))))
    case Mode.both{}:
      Le(Nat.add(Rln.Out.w(Cd.Ins.code(ins, 1n+m, q)), Blocks.w(bs1)),
        Nat.add(Nat.add(Nms.n80(), Nat.add(Nat.mul(4n, fc), Nat.mul(4n, ch))), Nat.add(Rln.Out.w(q), Blocks.w(bs))))

def mode.arm.gen.let(md: Mode, +nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +se1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +ch: Nat,
  +hs1: {ExpsSimple(Env.es(se1)) == True{} : Bool},
  +hn1: {Bwk.Env.n(se1) == 1n+n : Nat},
  hsub: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out -> {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se2, ke, m2, q, bs, ch),
  +q: Cd.Out) ->
  Mode.ArmOut(md, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), m, q, bs, bs1, By.Lets.cost(nr, Mode.r(md)), ch):
  match md hsub:
    case Mode.top{} hh:
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(Nat.add(Nms.n48(), Nat.add(By.Lets.cost(nr, 5n), ch)), Nms.n64()))
      +R = Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(q)))
      +es = Sl.Exp.locs(nr, 1n+m, Nil{})
      +se2 = Sl.Env.with(es, se1)
      +hs2 = env.with.simple(es, se1, exp.locs.simple(nr, 1n+m, Nil{}, {==}), hs1)
      +hn2 : {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se2), Nat.add(List.length(&2, Nt.Exp, es), Bwk.Env.n(se1)), Nat.add(nr, 1n+n), Bwk.env.with.n(es, se1),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, es), Bwk.Env.n(se1)), Nat.add(nr, Bwk.Env.n(se1)), Nat.add(nr, 1n+n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Bwk.Env.n(se1)), List.length(&2, Nt.Exp, es), nr,
              Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(nr, 0n), nr, exp.locs.len(nr, 1n+m, Nil{}), K.add.zero(nr))),
            Equal.cong(Nat, Nat, z => Nat.add(nr, z), Bwk.Env.n(se1), 1n+n, hn1)))
      +m2 = Nat.add(nr, 1n+m)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, m2))
      +sub = Cd.Ins.code(sub_ins, m2, q)
      +o1 = Cd.Ins.code(Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins), 1n+m, q)
      +hlc = lets.cost.r5(nr)
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins),
        Bwk.gen.with.c(Sl.Code.gen(c1, se2, ke, m2), 0n, c => Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, c))) :
        Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, 1n+m, q))), R)
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(o1)), Nat.mul(Nms.n16(), Nat.max(m2, Rto.Out.top(sub))), R,
        Li.lin([Rto.Out.top(o1), Nat.max(m2, Rto.Out.top(sub))], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (ins.fields.top(nr, j, m, 0n, sub_ins, 1n+m, q), {==})),
        mul16.max.le(m2, Rto.Out.top(sub), R,
          K.le.trans(Nat.mul(Nms.n16(), m2), T, R,
            Li.lin([m, nr, By.Lets.cost(nr, 5n), ch], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.v{2n}}],
              Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}},
              Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n48()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.k{Nms.n64()}}}, {==}, (hlc, {==})),
            As.max.l(T, Nat.mul(Nms.n16(), Rto.Out.top(q)))),
          K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(sub)), Nat.max(Nat.add(Nat.mul(Nms.n16(), m2), Nat.add(ch, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(q))), R, hh(se2, m2, q, hs2, hn2),
            max.mono(Nat.add(Nat.mul(Nms.n16(), m2), Nat.add(ch, Nms.n64())), T, Nat.mul(Nms.n16(), Rto.Out.top(q)), Nat.mul(Nms.n16(), Rto.Out.top(q)),
              Li.lin([m, nr, By.Lets.cost(nr, 5n), ch], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.v{2n}}],
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nms.n64()}}},
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n48()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.k{Nms.n64()}}}, {==}, (hlc, {==})),
              K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(q)))))))
    case Mode.both{} hh:
      +es = Sl.Exp.locs(nr, 1n+m, Nil{})
      +se2 = Sl.Env.with(es, se1)
      +hs2 = env.with.simple(es, se1, exp.locs.simple(nr, 1n+m, Nil{}, {==}), hs1)
      +hn2 : {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se2), Nat.add(List.length(&2, Nt.Exp, es), Bwk.Env.n(se1)), Nat.add(nr, 1n+n), Bwk.env.with.n(es, se1),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, es), Bwk.Env.n(se1)), Nat.add(nr, Bwk.Env.n(se1)), Nat.add(nr, 1n+n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Bwk.Env.n(se1)), List.length(&2, Nt.Exp, es), nr,
              Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(nr, 0n), nr, exp.locs.len(nr, 1n+m, Nil{}), K.add.zero(nr))),
            Equal.cong(Nat, Nat, z => Nat.add(nr, z), Bwk.Env.n(se1), 1n+n, hn1)))
      +m2 = Nat.add(nr, 1n+m)
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, m2))
      +sub = Cd.Ins.code(sub_ins, m2, q)
      +hw0 = both.w(Fa.Flat{c1, bs1, u1}, se2, ke, m2, q, bs, ch, hh(se2, m2, q, hs2, hn2))
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.let{}, Sl.Tree.none{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))),
        Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins),
        Bwk.gen.with.c(Sl.Code.gen(c1, se2, ke, m2), 0n, c => Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, c))) :
        Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, 1n+m, q)), Blocks.w(bs1)), Nat.add(Nat.add(Nms.n80(), Nat.add(Nat.mul(4n, By.Lets.cost(nr, 1n)), Nat.mul(4n, ch))), Nat.add(Rln.Out.w(q), Blocks.w(bs))))
      Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.fields(nr, j, Nt.Exp.loc{m}, 0n, sub_ins), 1n+m, q)), Rln.Out.w(sub), Blocks.w(bs1), nr, By.Lets.cost(nr, 1n), ch, Rln.Out.w(q), Blocks.w(bs)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n36(), Li.Ex.v{3n}}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}},
         Li.Hy{1n, Li.Ex.mul{Nms.n36(), Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, {==},
        (ins.fields.w(nr, j, m, 0n, sub_ins, 1n+m, q), (hw0, (lets.cost.r1(nr), {==}))))

def mode.arm.step(md: Mode, +ins: Nt.Ins, +c1: Fl.Code, +se2: Sl.Env, +ke: Nt.Exp, +m: Nat, +dm: Nat, +q: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +fc: Nat, +ch: Nat,
  ht: Le(Rto.Out.top(Cd.Ins.code(ins, 1n+m, q)), Nat.max(Nat.add(dm, m), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), q)))),
  hw: Le(Rln.Out.w(Cd.Ins.code(ins, 1n+m, q)), Nat.add(Nms.n80(), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), q)))),
  hsub: Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se2, ke, Nat.add(dm, m), q, bs, ch),
  +hdm: Le(Nat.mul(Nms.n16(), dm), Nms.n48())) ->
  Mode.ArmOut(md, ins, m, q, bs, bs1, fc, ch):
  match md hsub:
    case Mode.top{} hh:
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(Nat.add(Nms.n48(), Nat.add(fc, ch)), Nms.n64()))
      +R = Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(q)))
      +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), q)
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(ins, 1n+m, q))), Nat.mul(Nms.n16(), Nat.max(Nat.add(dm, m), Rto.Out.top(sub))), R,
        Li.lin([Rto.Out.top(Cd.Ins.code(ins, 1n+m, q)), Nat.max(Nat.add(dm, m), Rto.Out.top(sub))], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (ht, {==})),
        mul16.max.le(Nat.add(dm, m), Rto.Out.top(sub), R,
          K.le.trans(Nat.mul(Nms.n16(), Nat.add(dm, m)), T, R,
            Li.lin([dm, m, fc, ch], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n48()}}],
              Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n48()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.k{Nms.n64()}}}, {==}, (hdm, {==})),
            As.max.l(T, Nat.mul(Nms.n16(), Rto.Out.top(q)))),
          K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(sub)), Nat.max(Nat.add(Nat.mul(Nms.n16(), Nat.add(dm, m)), Nat.add(ch, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(q))), R, hh,
            max.mono(Nat.add(Nat.mul(Nms.n16(), Nat.add(dm, m)), Nat.add(ch, Nms.n64())), T, Nat.mul(Nms.n16(), Rto.Out.top(q)), Nat.mul(Nms.n16(), Rto.Out.top(q)),
              Li.lin([dm, m, fc, ch], [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n48()}}],
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nms.n64()}}},
                Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n48()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.k{Nms.n64()}}}, {==}, (hdm, {==})),
              K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(q)))))))
    case Mode.both{} Tuple{hw0, _}:
      +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, Nat.add(dm, m))), Nat.add(dm, m), q)
      Li.lin([Rln.Out.w(Cd.Ins.code(ins, 1n+m, q)), Rln.Out.w(sub), Blocks.w(bs1), fc, ch, Rln.Out.w(q), Blocks.w(bs)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==},
        (hw, (hw0, {==})))

def mode.arm.gen(+md: Mode, t: Sl.Tree, sp: Nt.Special, +nr: Nat, +j: List<&2, Word(8n)>, +n: Nat, +m: Nat, +se1: Sl.Env, +ke: Nt.Exp, +c1: Fl.Code, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +ch: Nat,
  et: {Sl.Tree.of(j, nr) == t : Sl.Tree},
  +hs1: {ExpsSimple(Env.es(se1)) == True{} : Bool},
  +hn1: {Bwk.Env.n(se1) == 1n+n : Nat},
  +hlt: {Nat.is_lt(nr, Nms.n16()) == True{} : Bool},
  hsub: @+se2: Sl.Env -> @+m2: Nat -> @+q: Cd.Out -> {ExpsSimple(Env.es(se2)) == True{} : Bool} -> {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} ->
    Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se2, ke, m2, q, bs, ch),
  +q: Cd.Out) ->
  Mode.ArmOut(md, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(sp), t, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), m, q, bs, bs1, By.Fields.cost(sp, nr, Mode.r(md)), ch):
  match t sp et:
    case Sl.Tree.node{} +sp0 et0:
      +se2 = Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1)
      +hs2 = env.with.simple([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1, {==}, hs1)
      +enr = K.p2.fst({nr == 2n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))), tree.of.node(j, nr, et0))
      +hn2 : {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 2n, enr) : {Bwk.Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Bwk.Env.n(se2), 2n+Bwk.Env.n(se1), 2n+(1n+n), Bwk.env.with.n([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], se1), Equal.cong(Nat, Nat, z => 2n+z, Bwk.Env.n(se1), 1n+n, hn1)))
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, 3n+m))
      +sub = Cd.Ins.code(sub_ins, 3n+m, q)
      +o2 = Cd.Exp.put(Sl.Exp.half(m, False{}), 2n+m, 2n+m, sub)
      +o1 = Cd.Exp.put(Sl.Exp.half(m, True{}), 1n+m, 1n+m, o2)
      +ins : Nt.Ins = Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), sub_ins}}
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(sp0), Sl.Tree.node{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), ins, arm.gen.node.c(Sl.Fields.of(sp0), nr, j, m, se1, ke, c1)) :
        Mode.ArmOut(md, _, m, q, bs, bs1, By.Fields.cost(sp0, nr, Mode.r(md)), ch)
      mode.arm.step(md, ins, c1, se2, ke, m, 3n, q, bs, bs1, u1, By.Fields.cost(sp0, nr, Mode.r(md)), ch,
        K.le.trans(Rto.Out.top(o1), Nat.max(2n+m, Rto.Out.top(o2)), Nat.max(3n+m, Rto.Out.top(sub)), exp.half.put.top(m, True{}, 1n+m, o2),
          As.max.le(2n+m, Rto.Out.top(o2), Nat.max(3n+m, Rto.Out.top(sub)),
            K.le.trans(2n+m, 3n+m, Nat.max(3n+m, Rto.Out.top(sub)), K.le.succ(2n+m, 2n+m, K.le.refl(2n+m)), As.max.l(3n+m, Rto.Out.top(sub))), exp.half.put.top(m, False{}, 2n+m, sub))),
        Li.lin([Rln.Out.w(o1), Rln.Out.w(o2), Rln.Out.w(sub)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n40()}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n40()}, Li.Ex.v{2n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.v{2n}}, {==}, (exp.half.put.w(m, True{}, 1n+m, o2), (exp.half.put.w(m, False{}, 2n+m, sub), {==}))),
        hsub(se2, 3n+m, q, hs2, hn2), {==})
    case Sl.Tree.leaf{} +sp0 et0:
      +se2 = Sl.Env.snoc(se1, Nt.Exp.loc{1n+m})
      +hs2 = env.snoc.simple(se1, Nt.Exp.loc{1n+m}, hs1, {==})
      +enr = K.p2.fst({nr == 1n : Nat}, Le(Nms.n1000(), By.Tree.cost(Sl.Tree.named(j))), tree.of.leaf(j, nr, et0))
      +hn2 : {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        (%Equal.sym(Nat, nr, 1n, enr) : {Bwk.Env.n(se2) == Nat.add(_, 1n+n) : Nat};
         Equal.trans(Nat, Bwk.Env.n(se2), 1n+Bwk.Env.n(se1), 1n+(1n+n), Bwk.env.snoc.n(se1, Nt.Exp.loc{1n+m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(se1), 1n+n, hn1)))
      +sub_ins = Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, 2n+m))
      +ins : Nt.Ins = Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], sub_ins}
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(sp0), Sl.Tree.leaf{}, nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), ins, arm.gen.leaf.c(Sl.Fields.of(sp0), nr, j, m, se1, ke, c1)) :
        Mode.ArmOut(md, _, m, q, bs, bs1, By.Fields.cost(sp0, nr, Mode.r(md)), ch)
      mode.arm.step(md, ins, c1, se2, ke, m, 2n, q, bs, bs1, u1, By.Fields.cost(sp0, nr, Mode.r(md)), ch,
        ins.fix1.top(Nt.Test.ptr{}, Nt.Exp.loc{m}, Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), sub_ins, 1n+m, q, {==}, {==}),
        Li.lin([Rln.Out.w(Cd.Ins.code(ins, 1n+m, q)), Rln.Out.w(Cd.Ins.code(sub_ins, 2n+m, q))],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.v{1n}}, {==},
          (ins.fix1.w(Nt.Test.ptr{}, Nt.Exp.loc{m}, Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), sub_ins, 1n+m, q, {==}, {==}), {==})),
        hsub(se2, 2n+m, q, hs2, hn2), {==})
    case Sl.Tree.none{} Nt.Special.none{} _:
      +es = Sl.Exp.loads(nr, m, 0n)
      +se2 = Sl.Env.with(es, se1)
      +hs2 = env.with.simple(es, se1, exp.loads.simple(nr, m, 0n,
        Li.lin([nr], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{Nms.n16()}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{Nms.n1000()}, {==}, (K.lt.le(nr, Nms.n16(), hlt), {==}))), hs1)
      +hn2 : {Bwk.Env.n(se2) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se2), Nat.add(List.length(&2, Nt.Exp, es), Bwk.Env.n(se1)), Nat.add(nr, 1n+n), Bwk.env.with.n(es, se1),
          (%Equal.sym(Nat, List.length(&2, Nt.Exp, es), nr, Bwk.exp.loads.len(nr, m, 0n)) : {Nat.add(_, Bwk.Env.n(se1)) == Nat.add(nr, 1n+n) : Nat};
           Equal.cong(Nat, Nat, z => Nat.add(nr, z), Bwk.Env.n(se1), 1n+n, hn1)))
      +ins = Bwk.Gen.c(Sl.Code.gen(c1, se2, ke, 1n+m))
      mode.arm.step(md, ins, c1, se2, ke, m, 1n, q, bs, bs1, u1, 0n, ch,
        As.max.r(1n+m, Rto.Out.top(Cd.Ins.code(ins, 1n+m, q))),
        Li.lin([Rln.Out.w(Cd.Ins.code(ins, 1n+m, q))], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.v{0n}}, {==}, {==}),
        hsub(se2, 1n+m, q, hs2, hn2), {==})
    case Sl.Tree.none{} Nt.Special.zero{} _: mode.arm.gen.let(md, nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.succ{} _: mode.arm.gen.let(md, nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.wnil{} _: mode.arm.gen.let(md, nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.wcon{} _: mode.arm.gen.let(md, nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)
    case Sl.Tree.none{} Nt.Special.u32{} _: mode.arm.gen.let(md, nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch, hs1, hn1, hsub, q)

def mode.case.wrap(md: Mode, +x: Fl.Atom, +j: List<&2, Word(8n)>, +nr: Nat, +n: Nat, +c1: Fl.Code, +c2: Fl.Code,
  +senv: Sl.Env, +se_h: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +bs1: List<&2, Fl.Block>, +u1: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +ch_cost: Nat, +cm_cost: Nat, +cost: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hn: {Bwk.Env.n(senv) == n : Nat},
  +hge: Le(Nat.add(Mode.pick(md, Nms.n146(), Nms.n106()), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(ch_cost, cm_cost))), cost),
  hch: @+q: Cd.Out -> Mode.ArmOut(md, Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Nt.Exp.loc{m}, 1n+m, Sl.Env.snoc(senv, Nt.Exp.loc{m}), env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), m, q, bs, bs1, By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), ch_cost),
  h1top: Mode.Bound(md, Fa.Flat{c1, bs1, u1}, se_h, ke, 1n+m, Cd.Out{0, 1n+m, Nil{}}, bs, ch_cost),
  hcm: Mode.Bound(md, Fa.Flat{c2, bs2, u2}, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, bs1, cm_cost)) ->
  Mode.Bound(md, Fa.Flat{Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}}, bs2, u2}, senv, ke, m, r, bs, cost):
  match md hge hch h1top hcm:
    case Mode.top{} +hg hh _ hm0:
      +se1 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +eat : {Sl.Env.at(se1, n) == Nt.Exp.loc{m} : Nt.Exp} = Bwk.env.snoc.at(senv, Nt.Exp.loc{m}, n, hn)
      +arm_ins = Bwk.Gen.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m))
      +ch_ins = Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)))
      +cm_ins = Bwk.Gen.c(Sl.Code.gen(c2, se1, ke, 1n+m))
      +th = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(Nat.add(Nms.n48(), Nat.add(By.Fields.cost(Nt.Special.of(j), nr, 5n), ch_cost)), Nms.n64()))
      +tm = Nat.add(Nat.mul(Nms.n16(), 1n+m), Nat.add(cm_cost, Nms.n64()))
      +T = Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64()))
      +harm : Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), Nat.mul(Nms.n16(), Rto.Out.top(r)))) =
        (%Equal.sym(Nt.Ins, arm_ins,
           Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)),
             Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins),
           Bwk.gen.or3.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(c2, se1, ke, 1n+m),
             x1 => x2 => x3 => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)), x1, x2, x3))) :
          Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, 1n+m, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), Nat.mul(Nms.n16(), Rto.Out.top(r))));
         %Equal.sym(Nt.Exp, Sl.Env.at(se1, n), Nt.Exp.loc{m}, eat) :
          Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), _), Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, _, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins), 1n+m, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), Nat.mul(Nms.n16(), Rto.Out.top(r))));
         arm.ins.top16(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Tree.named(j), m, ch_ins, cm_ins, 1n+m, r, th, tm, hh, hm0))
      +hM : Le(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), T) =
        As.max.le(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm), T,
          Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
          As.max.le(th, tm, T,
            Li.lin([m, By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost, cost],
              [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n146()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}],
              Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n48()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.k{Nms.n64()}}},
              Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{Nms.n64()}}}, {==}, (hg, {==})),
            Li.lin([m, By.Fields.cost(Nt.Special.of(j), nr, 5n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost, cost],
              [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n146()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}],
              Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nms.n64()}}},
              Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{Nms.n64()}}}, {==}, (hg, {==}))))
      +harmT : Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r)))) =
        K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r))), Nat.max(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), Nat.mul(Nms.n16(), Rto.Out.top(r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
          harm, max.mono(Nat.max(Nat.mul(Nms.n16(), 3n+m), Nat.max(th, tm)), T, Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)), hM, K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
      %Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}}, senv, ke, m)),
         Sl.Ins.norm(ex, arm_ins),
         Bwk.gen.with.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m), Fl.Norm.room(), c => Sl.Ins.norm(ex, c))) :
        Le(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(_, m, r))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r))), Nat.mul(Nms.n16(), Nat.max(1n+m, Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r)))), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
        Li.lin([Rto.Out.top(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r)), Nat.max(1n+m, Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r)))],
          [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==},
          (ins.fix1.top(Nt.Test.is_ctor{}, ex, ex, Sl.Rt.norm(), arm_ins, m, r, hex, hex), {==})),
        mul16.max.le(1n+m, Rto.Out.top(Cd.Ins.code(arm_ins, 1n+m, r)), Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
          K.le.trans(Nat.mul(Nms.n16(), 1n+m), T, Nat.max(T, Nat.mul(Nms.n16(), Rto.Out.top(r))),
            Li.lin([m, cost], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
            As.max.l(T, Nat.mul(Nms.n16(), Rto.Out.top(r)))), harmT))
    case Mode.both{} hg hh Tuple{_, ht1} Tuple{hmw, ht2}:
      +se1 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +ex = Sl.Atom.exp(senv, x)
      +hex = atom.simple(senv, x, hs)
      +eat : {Sl.Env.at(se1, n) == Nt.Exp.loc{m} : Nt.Exp} = Bwk.env.snoc.at(senv, Nt.Exp.loc{m}, n, hn)
      +arm_ins = Bwk.Gen.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m))
      +ch_ins = Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Nt.Exp.loc{m}, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)))
      +cm_ins = Bwk.Gen.c(Sl.Code.gen(c2, se1, ke, 1n+m))
      +wh = Nat.add(Nms.n80(), Nat.add(Nat.mul(4n, By.Fields.cost(Nt.Special.of(j), nr, 1n)), Nat.mul(4n, ch_cost)))
      +wm = Nat.mul(4n, cm_cost)
      +harm : Le(Nat.add(Rln.Out.w(Cd.Ins.code(arm_ins, 1n+m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nat.add(Nms.n50(), Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Rln.Out.w(r), Blocks.w(bs)))) =
        (%Equal.sym(Nt.Ins, arm_ins,
           Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)),
             Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins),
           Bwk.gen.or3.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, Sl.Env.at(se1, n), 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(c2, se1, ke, 1n+m),
             x1 => x2 => x3 => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), Sl.Env.at(se1, n)), x1, x2, x3))) :
          Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, 1n+m, r)), Blocks.w(bs2)), Nat.add(Nat.add(Nat.add(Nms.n50(), Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
         %Equal.sym(Nt.Exp, Sl.Env.at(se1, n), Nt.Exp.loc{m}, eat) :
          Le(Nat.add(Rln.Out.w(Cd.Ins.code(Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Exp.seen(Sl.Tree.named(j), _), Bwk.Gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, nr), nr, j, _, 1n+m, se1, env2 => n2 => Sl.Code.gen(c1, env2, ke, n2))), Sl.Ins.stuck(), cm_ins), 1n+m, r)), Blocks.w(bs2)),
            Nat.add(Nat.add(Nat.add(Nms.n50(), Nat.add(Tree.w(Sl.Tree.named(j)), Tree.w(Sl.Tree.named(j)))), Nat.add(wh, wm)), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
         both.arm.ins.w(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, c2, Fl.Atom.loc{n}, j, nr), j, nr, Sl.Tree.named(j), m, ch_ins, cm_ins, 1n+m, r, bs, bs1, bs2, wh, wm, hh, hmw))
      +hch_le : Le(ch_cost, cost) =
        Li.lin([By.Fields.cost(Nt.Special.of(j), nr, 1n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost, cost],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
          Li.Ex.v{2n}, Li.Ex.v{4n}, {==}, (hg, {==}))
      +hcm_le : Le(cm_cost, cost) =
        Li.lin([By.Fields.cost(Nt.Special.of(j), nr, 1n), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost, cost],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
          Li.Ex.v{3n}, Li.Ex.v{4n}, {==}, (hg, {==}))
      ((%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}}, senv, ke, m)),
          Sl.Ins.norm(ex, arm_ins),
          Bwk.gen.with.c(Sl.Code.gen(Fl.Code.arm{Fl.Atom.loc{n}, j, nr, c1, Fl.Code.stuck{}, c2}, se1, ke, 1n+m), Fl.Norm.room(), c => Sl.Ins.norm(ex, c))) :
         Le(Nat.add(Rln.Out.w(Cd.Ins.code(_, m, r)), Blocks.w(bs2)), Nat.add(Nat.mul(4n, cost), Nat.add(Rln.Out.w(r), Blocks.w(bs))));
        Li.lin([Rln.Out.w(Cd.Ins.code(Sl.Ins.norm(ex, arm_ins), m, r)), Rln.Out.w(Cd.Ins.code(arm_ins, 1n+m, r)), Blocks.w(bs2),
                Tree.w(Sl.Tree.named(j)), By.Tree.cost(Sl.Tree.named(j)), By.Fields.cost(Nt.Special.of(j), nr, 1n),
                ch_cost, cm_cost, cost, Rln.Out.w(r), Blocks.w(bs)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.v{1n}}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n50()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n80()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}}, Li.Ex.mul{4n, Li.Ex.v{7n}}}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}},
           Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}},
           Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n106()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}}, Li.Ex.v{8n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.v{10n}}}, {==},
          (ins.fix1.w(Nt.Test.is_ctor{}, ex, ex, Sl.Rt.norm(), arm_ins, m, r, hex, hex), (harm, (tree.w.le(Sl.Tree.named(j)), (hg, {==})))))),
       both.or.top(bs, bs1, bs2, ch_cost, cm_cost, cost, ht1, ht2, hch_le, hcm_le))

def mode.lit(md: Mode, +v: Cd0.Val, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool}, +hk: Le(2n, k)) ->
  Mode.Bound(md, Fa.Flat{Fa.Lit.code(v, n, a => m0 => Fl.Code.ret{a}), bs, u}, senv, ke, m, r, bs,
    Nat.add(Nat.add(Nms.n21(), Nat.add(Mode.r(md), Mode.o(md))), Nat.add(Nat.mul(2n, k), By.Lit.cost(v, Mode.r(md), Mode.o(md))))):
  match md:
    case Mode.top{}:
      +cost = Nat.add(Nms.n31(), Nat.add(Nat.mul(2n, k), By.Lit.cost(v, 5n, 5n)))
      +h = lit.code.top(v, n, senv, ke, m, r, Nms.n32(), hs, LitCont.ret{},
        +a => _ => +se2 => +m2 => +hs2 =>
          +M = Nat.max(Nat.add(Nat.mul(Nms.n16(), m2), Nms.n32()), Nat.mul(Nms.n16(), Rto.Out.top(r)))
          +hg = ins.give.top(Sl.Atom.exp(se2, a), ke, m2, r, atom.simple(se2, a, hs2), hke)
          K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Sl.Ins.give(Sl.Atom.exp(se2, a), ke), m2, r))), Nat.mul(Nms.n16(), Nat.max(2n+m2, Rto.Out.top(r))), M,
            Li.lin([Rto.Out.top(Cd.Ins.code(Sl.Ins.give(Sl.Atom.exp(se2, a), ke), m2, r)), Nat.max(2n+m2, Rto.Out.top(r))],
              [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (hg, {==})),
            mul16.max.le(2n+m2, Rto.Out.top(r), M,
              K.le.trans(Nat.mul(Nms.n16(), 2n+m2), Nat.add(Nat.mul(Nms.n16(), m2), Nms.n32()), M,
                Li.lin([m2], Nil{}, Li.Ex.mul{Nms.n16(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n32()}}, {==}, {==}),
                As.max.l(Nat.add(Nat.mul(Nms.n16(), m2), Nms.n32()), Nat.mul(Nms.n16(), Rto.Out.top(r)))),
              As.max.r(Nat.add(Nat.mul(Nms.n16(), m2), Nms.n32()), Nat.mul(Nms.n16(), Rto.Out.top(r))))))
      K.le.trans(Nat.mul(Nms.n16(), Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a => _ => Fl.Code.ret{a}), senv, ke, m)), m, r))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(v, 5n, 5n), Nms.n32())), Nat.mul(Nms.n16(), Rto.Out.top(r))),
        Nat.max(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())), Nat.mul(Nms.n16(), Rto.Out.top(r))), h,
        max.mono(Nat.add(Nat.mul(Nms.n16(), m), Nat.add(By.Lit.cost(v, 5n, 5n), Nms.n32())), Nat.add(Nat.mul(Nms.n16(), m), Nat.add(cost, Nms.n64())),
          Nat.mul(Nms.n16(), Rto.Out.top(r)), Nat.mul(Nms.n16(), Rto.Out.top(r)),
          Li.lin([m, k, By.Lit.cost(v, 5n, 5n)], Nil{},
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n32()}}},
            Li.Ex.add{Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n31()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.k{Nms.n64()}}}, {==}, {==}),
          K.le.refl(Nat.mul(Nms.n16(), Rto.Out.top(r)))))
    case Mode.both{}:
      +hlw = lit.code.w(v, n, senv, ke, m, r, Nms.n36(), hs, LitCont.ret{},
               +a => +n2 => +se2 => +m2 => +hs2 => ins.give.w(Sl.Atom.exp(se2, a), ke, m2, r, atom.simple(se2, a, hs2), hke))
      both.leaf(Fa.Lit.code(v, n, a => m0 => Fl.Code.ret{a}), senv, ke, m, r, bs, u, Nat.add(Nms.n24(), Nat.add(Nat.mul(2n, k), By.Lit.cost(v, 1n, 2n))),
        Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Lit.code(v, n, a => m0 => Fl.Code.ret{a}), senv, ke, m)), m, r)), By.Lit.cost(v, 1n, 2n), k, Rln.Out.w(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n36()}, Li.Ex.v{3n}}}}, Li.Hy{8n, Li.Ex.k{2n}, Li.Ex.v{2n}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n24()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, (hlw, (hk, {==}))))

# Unified code.walk (replaces BOTH code.self_top and code.both!)
# --------------------------------------------------------------

def mode.block(md: Mode, +fn: Nt.Fn, +w: Fl.Way, +nb: Nat, +rf: Fa.Flat, +bs: List<&2, Fl.Block>, +cost: Nat,
  h: Unit -> BlockBound(fn, w, nb, rf, bs, cost)) -> Mode.Block(md, fn, w, nb, rf, bs, cost):
  match md:
    case Mode.top{}: Unit{}
    case Mode.both{}: h(Unit{})

def code.walk(c: Cd0.Code, +md: Mode, +o: Fa.Place, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hsl: By.Slim(c),
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool},
  +hke: {Simple(ke) == True{} : Bool},
  +hn: {Bwk.Env.n(senv) == n : Nat},
  +he: Bwk.EnvMatch(fenv, kn),
  +hk: Le(2n, k)) ->
  Mode.Bound(md, Fa.Code.flat(c, o, fenv, n, bs, u), senv, ke, m, r, bs, By.Code.cost(c, Mode.r(md), Mode.o(md), kn, k, late)):
  match c hsl:
    case Cd0.Code.stuck{} _:
      mode.stuck(md, senv, ke, m, r, bs, u, Nat.add(2n, By.Late(late, Mode.r(md), Mode.o(md))),
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md))], Nil{}, Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==}))
    case Cd0.Code.ret{+a} _:
      +fa = Fa.Atom.flat(fenv, a)
      +ea = Sl.Atom.exp(senv, fa)
      +hea = atom.simple(senv, fa, hs)
      mode.leaf(md, Fl.Code.ret{fa}, senv, ke, m, r, bs, u, 2n, Nms.n36(),
        Nat.add(8n, Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nat.mul(2n, k), By.Atom.price(a, kn, Mode.r(md))))),
        ins.give.top(ea, ke, m, r, hea, hke), ins.give.w(ea, ke, m, r, hea, hke), {==},
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), k, By.Atom.price(a, kn, Mode.r(md))], [Li.Hy{8n, Li.Ex.k{2n}, Li.Ex.v{1n}}],
          Li.Ex.k{Nms.n36()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}}, {==}, (hk, {==})))
    case Cd0.Code.lit{+v} _:
      mode.lit(md, v, n, senv, ke, m, r, bs, u, k, hs, hke, hk)
    case Cd0.Code.eval{+a} _:
      +fa = Fa.Atom.flat(fenv, a)
      +ea = Sl.Atom.exp(senv, fa)
      +hea = atom.simple(senv, fa, hs)
      mode.leaf(md, Fl.Code.eval{fa}, senv, ke, m, r, bs, u, 2n, Nms.n162(),
        Nat.add(Nms.n50(), Nat.add(Nat.mul(3n, By.Late(late, Mode.r(md), Mode.o(md))), Nat.add(Nat.mul(4n, k), Nat.mul(8n, By.Atom.price(a, kn, Mode.r(md)))))),
        ins.eval.top(ea, ke, m, r, hea, hke), ins.eval.w(ea, ke, m, r, hea, hke), {==},
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), k, By.Atom.price(a, kn, Mode.r(md))], [Li.Hy{Nms.n16(), Li.Ex.k{2n}, Li.Ex.v{1n}}],
          Li.Ex.k{Nms.n162()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n50()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{8n, Li.Ex.v{2n}}}}}}, {==}, (hk, {==})))
    case Cd0.Code.app{+q, +ff, +a} _:
      +fff = Fa.Atom.flat(fenv, ff)
      +fa = Fa.Atom.flat(fenv, a)
      +ef = Sl.Atom.exp(senv, fff)
      +ea = Sl.Atom.exp(senv, fa)
      +hef = atom.simple(senv, fff, hs)
      +hea = atom.simple(senv, fa, hs)
      mode.leaf(md, Fl.Code.app{q, fff, fa}, senv, ke, m, r, bs, u, 2n, Nms.n106(),
        Nat.add(By.Two(q, Nms.n31(), Nms.n39()), Nat.add(Nat.mul(2n, By.Late(late, Mode.r(md), Mode.o(md))), Nat.add(k, Nat.add(Nat.mul(5n, By.Atom.price(ff, kn, Mode.r(md))), By.Atom.price(a, kn, Mode.r(md)))))),
        ins.app.top(q, ef, ea, ke, m, r, hef, hea, hke), ins.app.w(q, ef, ea, ke, m, r, hef, hea, hke), {==},
        Li.lin([By.Two(q, Nms.n31(), Nms.n39()), By.Late(late, Mode.r(md), Mode.o(md)), k, By.Atom.price(ff, kn, Mode.r(md)), By.Atom.price(a, kn, Mode.r(md))],
          [Li.Hy{4n, Li.Ex.k{Nms.n31()}, Li.Ex.v{0n}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{2n}}],
          Li.Ex.k{Nms.n106()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}}}, {==},
          (Bwk.two.ge(q, Nms.n31(), Nms.n39(), {==}), (hk, {==}))))
    case Cd0.Code.apply{+t, +ff, +p} _:
      +fff = Fa.Atom.flat(fenv, ff)
      +fp = Fa.Atom.flat(fenv, p)
      +ef = Sl.Atom.exp(senv, fff)
      +ep = Sl.Atom.exp(senv, fp)
      +es = {[ef, ep, ke] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(ef), Simple(ep) && (Simple(ke) && True{}), atom.simple(senv, fff, hs),
               K.and.i(Simple(ep), Simple(ke) && True{}, atom.simple(senv, fp, hs), K.and.i(Simple(ke), True{}, hke, {==})))
      mode.leaf(md, Fl.Code.apply{t, fff, fp}, senv, ke, m, r, bs, u, 2n, Nms.n28(),
        Nat.add(2n, Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(k, Nat.add(By.Atom.price(ff, kn, Mode.r(md)), By.Atom.price(p, kn, Mode.r(md)))))),
        jump.put.top(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, m, r, hes),
        jump.put.w(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, m, r, hes), {==},
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), k, By.Atom.price(ff, kn, Mode.r(md)), By.Atom.price(p, kn, Mode.r(md))],
          [Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{3n}}],
          Li.Ex.k{Nms.n28()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}}, {==},
          (hk, (Bwk.atom.price.ge2(fenv, kn, ff, Mode.r(md), mode.r.ge1(md), he), (Bwk.atom.price.ge2(fenv, kn, p, Mode.r(md), mode.r.ge1(md), he), {==})))))
    case Cd0.Code.call{+fn, +as} _:
      +fas = Fa.Atoms.flat(fenv, as)
      +ds = Fa.Place.args(o, fn)
      +cost = Nat.add(13n, Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(k, By.Args.cost(as, kn, Mode.r(md)))))
      +hag = Bwk.args.cost.ge(as, fenv, kn, Mode.r(md), mode.r.ge1(md), he)
      +hc : Le(Nat.add(Mode.pick(md, 0n, Nms.n20()), Nat.mul(Mode.pick(md, Nms.n16(), Nms.n31()), List.length(&2, Fl.Atom, fas))), Nat.mul(Mode.pick(md, 1n, 4n), cost)) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, fas), List.length(&2, Cd0.Atom, as), Bwk.atoms.flat.len(fenv, as)) :
          Le(Nat.add(Mode.pick(md, 0n, Nms.n20()), Nat.mul(Mode.pick(md, Nms.n16(), Nms.n31()), _)), Nat.mul(Mode.pick(md, 1n, 4n), cost));
         mode.call.hc(md, as, kn, k, late, hk, hag))
      mode.call(md, Fa.Atoms.fit(ds, fas), ds, fn, fas, n, {==}, senv, ke, m, r, bs, u, cost, hs, hke, hc)
    case Cd0.Code.jump{+fn} _:
      +hes = K.and.i(Simple(ke), True{}, hke, {==})
      mode.leaf(md, Fl.Code.jump{Nt.Fn.call(fn), Nil{}}, senv, ke, m, r, bs, u, 2n, 12n,
        Nat.add(5n, Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), k)),
        jump.put.top([ke], Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, hes),
        jump.put.w([ke], Cd.Word32.fn{Nt.Fn.call(fn)}, 0n, m, r, hes), {==},
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), k], [Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{1n}}],
          Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, (hk, {==})))
    case Cd0.Code.min{+a, +b} _:
      +fa = Fa.Atom.flat(fenv, a)
      +fb = Fa.Atom.flat(fenv, b)
      +ea = Sl.Atom.exp(senv, fa)
      +eb = Sl.Atom.exp(senv, fb)
      +es = {[ea, eb] : List<&2, Nt.Exp>}
      +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, fa, hs), K.and.i(Simple(eb), True{}, atom.simple(senv, fb, hs), {==}))
      +if_ins : Nt.Ins = Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke)}
      +o_if = Cd.Ins.code(if_ins, 1n+m, r)
      +o_call = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, o_if)
      +ht_if : Le(Rto.Out.top(o_if), Nat.max(3n+m, Rto.Out.top(r))) =
        K.le.trans(Rto.Out.top(o_if), Nat.max(Nat.max(2n+m, Nat.max(0n, 3n+m)), Rto.Out.top(r)), Nat.max(3n+m, Rto.Out.top(r)),
          ins.if.simple.top(Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke), 1n+m, r, 0n, 3n+m, {==}, {==},
            +q => (%Equal.sym(Nat, Rto.Out.top(Cd.Ins.code(Sl.Ins.stuck(), 1n+m, q)), Rto.Out.top(q), ins.stuck.top(1n+m, q)) : Le(_, Nat.max(0n, Rto.Out.top(q))); As.max.r(0n, Rto.Out.top(q))),
            ins.give.top(Nt.Exp.loc{m}, ke, 1n+m, r, {==}, hke)),
          max.mono(Nat.max(2n+m, Nat.max(0n, 3n+m)), 3n+m, Rto.Out.top(r), Rto.Out.top(r),
            As.max.le(2n+m, Nat.max(0n, 3n+m), 3n+m, K.le.succ(2n+m, 2n+m, K.le.refl(2n+m)), As.max.le(0n, 3n+m, 3n+m, K.le.of_zero(3n+m), K.le.refl(3n+m))), K.le.refl(Rto.Out.top(r))))
      +ht_call : Le(Rto.Out.top(o_call), Nat.max(3n+m, Rto.Out.top(r))) =
        K.le.trans(Rto.Out.top(o_call), Nat.max(Nat.max(1n+m, 1n+m), Rto.Out.top(o_if)), Nat.max(3n+m, Rto.Out.top(r)),
          call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, o_if, hes),
          As.max.le(Nat.max(1n+m, 1n+m), Rto.Out.top(o_if), Nat.max(3n+m, Rto.Out.top(r)),
            K.le.trans(Nat.max(1n+m, 1n+m), 3n+m, Nat.max(3n+m, Rto.Out.top(r)),
              As.max.le(1n+m, 1n+m, 3n+m, Li.lin([m], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, {==}, {==}), Li.lin([m], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, {==}, {==})), As.max.l(3n+m, Rto.Out.top(r))), ht_if))
      +hw_if = ins.if.simple.w(Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{m}, ke), 1n+m, r, 6n, Nms.n36(), {==}, {==},
                 +q => ins.stuck.w(1n+m, q), ins.give.w(Nt.Exp.loc{m}, ke, 1n+m, r, {==}, hke))
      +hw_call : Le(Rln.Out.w(o_call), Nat.add(Nms.n86(), Rln.Out.w(r))) =
        Li.lin([Rln.Out.w(o_call), Rln.Out.w(o_if), Rln.Out.w(r)],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n22()}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n64()}, Li.Ex.v{2n}}}],
          Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n86()}, Li.Ex.v{2n}}, {==},
          (call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, m, 0n, m, o_if, hes), (hw_if, {==})))
      mode.leaf(md, Fl.Code.min{fa, fb}, senv, ke, m, r, bs, u, 3n, Nms.n86(),
        Nat.add(Nat.add(Nms.n25(), Nat.mul(4n, Mode.r(md))), Nat.add(By.Late(late, Mode.r(md), Mode.o(md)), Nat.add(Nat.mul(2n, k), Nat.add(By.Atom.price(a, kn, Mode.r(md)), By.Atom.price(b, kn, Mode.r(md)))))),
        ht_call, hw_call, {==},
        Li.lin([Mode.r(md), By.Late(late, Mode.r(md), Mode.o(md)), k, By.Atom.price(a, kn, Mode.r(md)), By.Atom.price(b, kn, Mode.r(md))], [Li.Hy{8n, Li.Ex.k{2n}, Li.Ex.v{2n}}],
          Li.Ex.k{Nms.n86()}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n25()}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, {==}, (hk, {==})))
    case Cd0.Code.push{+f, +as, +d} Tuple{Tuple{hone, _}, Tuple{+hf_slim, hd_slim}}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +x1 = By.Code.cost(f, 1n, 2n, fe, 6n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 6n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 6n, False{})
      +bf = By.Block.cost(f, fe, 2n, 6n, x1, x2, x3)
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn, 1n+Mode.r(md), True{})
      +cost = By.Code.cost(Cd0.Code.push{f, as, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +hok = Bwk.caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{}))
      +ecnt = Bwk.caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hrel = Bwk.caps.ok.rel(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), By.Caps.count(xs), ecnt) : Le(_, 1n);
         K.le.trans(By.Caps.count(xs), List.length(&2, By.Know, xs), 1n, Bwk.caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), Bwk.atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb : Nat = 1n+List.length(&2, Fl.Atom, Bwk.Caps.as(cp))
      +se_f = Sl.Env.of(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n))
      +ke_f : Nt.Exp = Nt.Exp.load{Nt.Exp.loc{1n}, 1n}
      +hnb_le : Le(Nat.add(nb, 2n), Nms.n1000()) =
        Li.lin([List.length(&2, Fl.Atom, Bwk.Caps.as(cp))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.k{Nms.n1000()}, {==}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n), held.env.simple(nb, Nt.Exp.loc{0n}, 1n, 2n, {==}, hnb_le))
      +hn_f : {Bwk.Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se_f), List.length(&2, Nt.Exp, Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n)), nb,
          env.of.n(Sl.Held.env(nb, Nt.Exp.loc{0n}, 1n, 2n)), held.env.len(nb, Nt.Exp.loc{0n}, 1n, 2n))
      +he_f : Bwk.EnvMatch(Fa.Env.of(Bwk.Caps.env(cp)), fe) = Bwk.env.of.match(Bwk.Caps.env(cp), fe, hrel)
      mode.push(md, cp, o,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => Fa.Code.flat(d, o, fenv, n, bs2, u2),
        senv, ke, m, r, bs, bf, csub, cost, hs, hke, hle1,
        +fn => mode.block(md, fn, Fl.Way.frame{}, nb, Fa.Code.flat(f, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u), bs, bf,
          _ => block.both(f, o, fn, Fl.Way.frame{}, nb, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, fe, 6n, x1, x2, x3, {==}, hs_f, {==}, {==}, {==},
            code.walk(f, Mode.both{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 6n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==}),
            code.walk(f, Mode.top{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 6n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==}))),
        +bs2 => +u2 => code.walk(d, md, o, fenv, n, bs2, u2, senv, Nt.Exp.loc{m}, 1n+m, r, kn, 1n+Mode.r(md), True{}, hd_slim, hs, {==}, hn, he, mode.r1.ge2(md)),
        Li.lin([Mode.r(md), Mode.o(md), k, By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, csub], Nil{},
          Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{5n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), k, By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, csub], [Li.Hy{4n, Li.Ex.k{2n}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.k{Nms.n44()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}},
          Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, {==}, (hk, {==})),
        Li.lin([Mode.r(md), Mode.o(md), k, By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, csub], Nil{}, Li.Ex.v{4n},
          Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), k, By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, csub], Nil{}, Li.Ex.v{5n},
          Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, {==}, {==}))
    case Cd0.Code.clo{+q, +f, +as, +d} Tuple{Tuple{hone, hd_ret}, +hf_slim}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      +bf = By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3)
      +hok = Bwk.caps.ok(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], he, ({==}, Unit{}))
      +ecnt = Bwk.caps.ok.len(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hrel = Bwk.caps.ok.rel(as, fenv, kn, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, Bwk.caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), Bwk.atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb : Nat = 1n+List.length(&2, Fl.Atom, Bwk.Caps.as(cp))
      +nw = Sl.Fun.words(q)
      +se_f = Sl.Env.of(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n))
      +ke_f : Nt.Exp = Nt.Exp.loc{2n}
      +hnb_le : Le(Nat.add(nb, 1n), Nms.n1000()) =
        Li.lin([List.length(&2, Fl.Atom, Bwk.Caps.as(cp))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(nb, Nt.Exp.loc{1n}, 0n, 1n, {==}, hnb_le))
      +hn_f : {Bwk.Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se_f), List.length(&2, Nt.Exp, Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n)), nb,
          env.of.n(Sl.Held.env(nb, Nt.Exp.loc{1n}, 0n, 1n)), held.env.len(nb, Nt.Exp.loc{1n}, 0n, 1n))
      +he_f : Bwk.EnvMatch(Fa.Env.of(Bwk.Caps.env(cp)), fe) = Bwk.env.of.match(Bwk.Caps.env(cp), fe, hrel)
      +c0 = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(Nat.add(Nms.n23(), Nat.add(Nat.mul(3n, Mode.r(md)), Mode.o(md))), By.Caps.cost(xs, Mode.r(md), Mode.o(md))), Nat.add(bf, c1))
      %Bwk.hold.cost.eq(cnt, Mode.r(md), Mode.o(md), xs, bf, kw => lt => By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [kw]), k, lt), late) :
        Mode.Bound(md, Fa.Code.flat(Cd0.Code.clo{q, f, as, d}, o, fenv, n, bs, u), senv, ke, m, r, bs, _)
      mode.hold(md, HoldKind.clo{q}, cp, o, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => mode.block(md, fn, Fl.Way.fun{q}, nb, Fa.Code.flat(f, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u), bs, bf,
          _ => (%Bwk.fun.words.eq(q) : BlockBound(fn, Fl.Way.fun{q}, nb, Fa.Code.flat(f, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u), bs, By.Block.cost(f, fe, _, 2n, x1, x2, x3));
                block.both(f, o, fn, Fl.Way.fun{q}, nb, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, fe, 2n, x1, x2, x3, {==}, hs_f, {==}, Bwk.fun.words.le4(q), {==},
                  code.walk(f, Mode.both{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, Cd.Out{0, nw, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==}),
                  code.walk(f, Mode.top{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, nw, Cd.Out{0, nw, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==})))),
        +fn => +bs2 => +u2 => code.walk(d, md, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          Bwk.ret.slim(d, hd_ret), hs, hke, hn, Bwk.env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.walk(d, md, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{},
          Bwk.ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
          Equal.trans(Nat, Bwk.Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn)),
          Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md)), hk),
        Li.lin([bf, c0], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}),
        Li.lin([bf, c0], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
        Li.lin([bf, c0], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{4n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{},
          Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}},
          Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.v{3n},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.v{4n},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}))
    case Cd0.Code.exp{+f, +as, +d} Tuple{Tuple{hone, hd_ret}, +hf_slim}:
      +cp = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 0n, Nil{})
      +xs = By.Atoms.know(as, kn)
      +cnt = By.Caps.count(xs)
      +fe = By.Caps.know(xs, Nil{})
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      +bf = By.Block.cost(f, fe, 2n, 2n, x1, x2, x3)
      +hok = Bwk.caps.ok(as, fenv, kn, 0n, Nil{}, Nil{}, he, Unit{})
      +ecnt = Bwk.caps.ok.len(as, fenv, kn, 0n, Nil{}, Nil{}, hok)
      +hrel = Bwk.caps.ok.rel(as, fenv, kn, 0n, Nil{}, Nil{}, hok)
      +hle1 : Le(List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), 1n) =
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, Bwk.Caps.as(cp)), cnt, ecnt) : Le(_, 1n);
         K.le.trans(cnt, List.length(&2, By.Know, xs), 1n, Bwk.caps.count.le(xs),
           (%Equal.sym(Nat, List.length(&2, By.Know, xs), List.length(&2, Cd0.Atom, as), Bwk.atoms.know.len(as, kn)) : Le(_, 1n);
            K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))))
      +nb = List.length(&2, Fl.Atom, Bwk.Caps.as(cp))
      +se_f = Sl.Env.of(Sl.Exp.loads(nb, 0n, 1n))
      +ke_f : Nt.Exp = Nt.Exp.loc{1n}
      +hnb_le : Le(Nat.add(nb, 1n), Nms.n1000()) =
        Li.lin([nb], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (hle1, {==}))
      +hs_f = env.of.simple(Sl.Exp.loads(nb, 0n, 1n), exp.loads.simple(nb, 0n, 1n, hnb_le))
      +hn_f : {Bwk.Env.n(se_f) == nb : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se_f), List.length(&2, Nt.Exp, Sl.Exp.loads(nb, 0n, 1n)), nb,
          env.of.n(Sl.Exp.loads(nb, 0n, 1n)), Bwk.exp.loads.len(nb, 0n, 1n))
      +he_f : Bwk.EnvMatch(Fa.Env.of(Bwk.Caps.env(cp)), fe) = Bwk.env.of.match(Bwk.Caps.env(cp), fe, hrel)
      +c0 = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.imm{}]), k, late)
      +c1 = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{})
      +cost0 = Nat.add(bf, c0)
      +cost1 = Nat.add(Nat.add(Nat.add(Nms.n23(), Nat.add(Nat.mul(3n, Mode.r(md)), Mode.o(md))), By.Caps.cost(xs, Mode.r(md), Mode.o(md))), Nat.add(bf, c1))
      %Bwk.hold.cost.eq(cnt, Mode.r(md), Mode.o(md), xs, bf, kw => lt => By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [kw]), k, lt), late) :
        Mode.Bound(md, Fa.Code.flat(Cd0.Code.exp{f, as, d}, o, fenv, n, bs, u), senv, ke, m, r, bs, _)
      mode.hold(md, HoldKind.exp{}, cp, o, n,
        as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2),
        senv, ke, m, r, bs, cnt, bf, c0, c1, cost0, cost1, ecnt, hle1, hs,
        +fn => mode.block(md, fn, Fl.Way.exp{}, nb, Fa.Code.flat(f, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u), bs, bf,
          _ => block.both(f, o, fn, Fl.Way.exp{}, nb, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, fe, 2n, x1, x2, x3, {==}, hs_f, {==}, {==}, {==},
            code.walk(f, Mode.both{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==}),
            code.walk(f, Mode.top{}, o, Fa.Env.of(Bwk.Caps.env(cp)), nb, bs, u, se_f, ke_f, 2n, Cd.Out{0, 2n, Nil{}}, fe, 2n, False{}, hf_slim, hs_f, {==}, hn_f, he_f, {==}))),
        +fn => +bs2 => +u2 => code.walk(d, md, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}), n, bs2, u2, senv, ke, m, r, By.Env.with(kn, [By.Know.imm{}]), k, late,
          Bwk.ret.slim(d, hd_ret), hs, hke, hn, Bwk.env.match.push(fenv, kn, By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn, Fl.Val.nil{}}}}, he, Unit{}), hk),
        +bs2 => +u2 => code.walk(d, md, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), 1n+n, bs2, u2, Sl.Env.snoc(senv, Nt.Exp.loc{m}), ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{},
          Bwk.ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
          Equal.trans(Nat, Bwk.Env.n(Sl.Env.snoc(senv, Nt.Exp.loc{m})), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn)),
          Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md)), hk),
        Li.lin([bf, c0], Nil{}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}),
        Li.lin([bf, c0], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
        Li.lin([bf, c0], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.v{4n}},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{},
          Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}},
          Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.v{3n},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}),
        Li.lin([Mode.r(md), Mode.o(md), By.Caps.cost(xs, Mode.r(md), Mode.o(md)), bf, c1], Nil{}, Li.Ex.v{4n},
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, {==}))
    case Cd0.Code.pap{+j, +q, +a, +d} hd_ret:
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{})
      +cost = By.Code.cost(Cd0.Code.pap{j, q, a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.walk(d, md, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{},
                Bwk.ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Bwk.Env.n(se2), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn)),
                Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md)), hk)
      +hge : Le(Nat.add(Mode.pick(md, Nms.n57(), Nms.n35()), csub), cost) = mode.pap.ge(md, a, kn, csub)
      +hct : Le(csub, cost) = Li.lin([Mode.pick(md, Nms.n57(), Nms.n35()), csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      mode.flat.with(md, Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 => mode.stuck.from(md, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +es = {[Nt.Exp.imm{Nt.Wd.hdr{2n, Fa.Fn.pap(j, q)}}, ea] : List<&2, Nt.Exp>}
          +hes = K.and.i(True{}, Simple(ea) && True{}, {==}, K.and.i(Simple(ea), True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), {==}))
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}), c => Sl.Op.ins(Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, senv, m, c))
          mode.step(md, Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, c0, senv, se2, ke, m, 1n, r, bs, bs2, u2, 2n, Nms.n32(), Nms.n57(), Nms.n35(), csub, cost,
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.fun{}, es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(Cd.Cell.put(Nt.Cell.fun{}, es, m, sub)), Nat.max(Nat.max(1n+m, 2n+m), Rto.Out.top(sub)), Nat.max(2n+m, Rto.Out.top(sub)),
               cell.put.top(Nt.Cell.fun{}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, 2n+m), 2n+m, Rto.Out.top(sub), Rto.Out.top(sub), As.max.le(1n+m, 2n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.refl(2n+m)), K.le.refl(Rto.Out.top(sub))))),
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.fun{}, es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n32(), Rln.Out.w(sub)));
             cell.put.w(Nt.Cell.fun{}, es, m, sub, hes)),
            (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hge, {==}, {==}, {==}))
    case Cd0.Code.tup{+q, +a, +b, +d} hd_ret:
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{})
      +cost = By.Code.cost(Cd0.Code.tup{q, a, b, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.walk(d, md, o, Fa.Env.level(fenv, n), 1n+n, bs, u, se2, ke, 1n+m, r, By.Env.with(kn, [By.Know.loc(Mode.r(md))]), k, True{},
                Bwk.ret.slim(d, hd_ret), env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Bwk.Env.n(se2), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn)),
                Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md)), hk)
      +hge : Le(Nat.add(Mode.pick(md, Nms.n87(), Nms.n51()), csub), cost) = mode.tup.ge(md, a, b, kn, csub)
      +hct : Le(csub, cost) = Li.lin([Mode.pick(md, Nms.n87(), Nms.n51()), csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      mode.flat.with(md, Fa.Code.flat(d, o, Fa.Env.level(fenv, n), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 => mode.stuck.from(md, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))
          +eb = Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Atom.flat(fenv, a), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Atom.flat(fenv, b), hs), {==}))
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}), c => Sl.Op.ins(Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, senv, m, c))
          mode.step(md, Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, c0, senv, se2, ke, m, 1n, r, bs, bs2, u2, 2n, Nms.n32(), Nms.n87(), Nms.n51(), csub, cost,
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.pair{q}, es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(Cd.Cell.put(Nt.Cell.pair{q}, es, m, sub)), Nat.max(Nat.max(1n+m, 2n+m), Rto.Out.top(sub)), Nat.max(2n+m, Rto.Out.top(sub)),
               cell.put.top(Nt.Cell.pair{q}, es, m, sub, hes),
               max.mono(Nat.max(1n+m, 2n+m), 2n+m, Rto.Out.top(sub), Rto.Out.top(sub), As.max.le(1n+m, 2n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.refl(2n+m)), K.le.refl(Rto.Out.top(sub))))),
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c0}, senv, ke, m)), Nt.Ins.cell{Nt.Cell.pair{q}, es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n32(), Rln.Out.w(sub)));
             cell.put.w(Nt.Cell.pair{q}, es, m, sub, hes)),
            (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hge, {==}, {==}, {==}))
    case Cd0.Code.con{+a, +b, +d} hd_slim:
      +sx = Fa.Env.sym(fenv, a)
      +sy = Fa.Env.sym(fenv, b)
      +kn2 = By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}])
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.con{a, b, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +se2 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hsub = code.walk(d, md, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u, se2, ke, 1n+m, r, kn2, k, False{},
                hd_slim, env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==}), hke,
                Equal.trans(Nat, Bwk.Env.n(se2), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn)),
                Bwk.env.match.push(fenv, kn, By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}, Fa.Sym.list{n, sx, sy}, he, (Bwk.env.sym.match(fenv, kn, a, he), Bwk.env.sym.match(fenv, kn, b, he))), hk)
      +hge : Le(Nat.add(Mode.pick(md, Nms.n16(), 8n), csub), cost) = mode.con.ge(md, a, b, kn, late, csub)
      +hct : Le(csub, cost) = Li.lin([Mode.pick(md, Nms.n16(), 8n), csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      mode.flat.with(md, Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n, sx, sy}), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c3}, senv, ke, m, r, bs, cost,
        +bs2 => +u2 => ec0 => mode.stuck.from(md, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hct),
        +c0 => +bs2 => +u2 => ec0 =>
          +ea = Sl.Atom.exp(senv, Fa.Sym.at(sx))
          +eb = Sl.Atom.exp(senv, Fa.Sym.at(sy))
          +es = {[ea, eb] : List<&2, Nt.Exp>}
          +hes = K.and.i(Simple(ea), Simple(eb) && True{}, atom.simple(senv, Fa.Sym.at(sx), hs), K.and.i(Simple(eb), True{}, atom.simple(senv, Fa.Sym.at(sy), hs), {==}))
          +sub = Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m)), 1n+m, r)
          +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 1n+m), Fl.Op.room(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}), c => Sl.Op.ins(Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, senv, m, c))
          mode.step(md, Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, c0, senv, se2, ke, m, 1n, r, bs, bs2, u2, 2n, Nms.n22(), Nms.n16(), 8n, csub, cost,
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)), Nt.Ins.call{Sl.Rt.cons(), es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
             K.le.trans(Rto.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub)),
               Nat.max(Nat.max(1n+m, 1n+m), Rto.Out.top(sub)), Nat.max(2n+m, Rto.Out.top(sub)),
               call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub, hes),
               max.mono(Nat.max(1n+m, 1n+m), 2n+m, Rto.Out.top(sub), Rto.Out.top(sub), As.max.le(1n+m, 1n+m, 2n+m, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))), K.le.refl(Rto.Out.top(sub))))),
            (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c0}, senv, ke, m)), Nt.Ins.call{Sl.Rt.cons(), es, Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 1n+m))}, eg) :
              Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n22(), Rln.Out.w(sub)));
             call.put.w(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, m, 0n, m, sub, hes)),
            (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); hsub), hge, {==}, {==}, {==}))
    case Cd0.Code.open{+a, +d} hd_slim:
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [By.Know.loc(Mode.r(md)), By.Know.loc(Mode.r(md))]), k, False{})
      +oc = By.Code.cost(Cd0.Code.open{a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      mode.open(md, By.Atom.know(a, kn), Fa.Env.sym(fenv, a), n, late,
        x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u),
        x => y => l => By.Code.cost(d, Mode.r(md), Mode.o(md), By.Env.with(kn, [x, y]), k, l),
        csub, oc, {==}, {==}, senv, ke, m, r, bs, hs, Bwk.env.sym.match(fenv, kn, a, he),
        +k1 => +k2 => +s1 => +s2 => h1 => h2 =>
          +he2 : Bwk.EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), By.Env.with(kn, [k1, k2])) =
            (%K.app.assoc(By.Know, kn, [k1], [k2]) : Bwk.EnvMatch(Fa.Env.push(Fa.Env.push(fenv, s1), s2), _);
             Bwk.env.match.push(Fa.Env.push(fenv, s1), By.Env.with(kn, [k1]), k2, s2, Bwk.env.match.push(fenv, kn, k1, s1, he, h1), h2))
          code.walk(d, md, o, Fa.Env.push(Fa.Env.push(fenv, s1), s2), n, bs, u, senv, ke, m, r, By.Env.with(kn, [k1, k2]), k, late, hd_slim, hs, hke, hn, he2, hk),
        (%K.app.assoc(By.Know, kn, [By.Know.loc(Mode.r(md))], [By.Know.loc(Mode.r(md))]) :
          Mode.Bound(md, Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, bs, By.Code.cost(d, Mode.r(md), Mode.o(md), _, k, False{}));
         code.walk(d, md, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u,
           Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv), ke, 2n+m, r, By.Env.with(By.Env.with(kn, [By.Know.loc(Mode.r(md))]), [By.Know.loc(Mode.r(md))]), k, False{},
           hd_slim, env.with.simple(Sl.Exp.locs(2n, m, Nil{}), senv, {==}, hs), hke,
           Equal.trans(Nat, Bwk.Env.n(Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), senv)), 2n+Bwk.Env.n(senv), 2n+n, Bwk.env.with.n(Sl.Exp.locs(2n, m, Nil{}), senv), Equal.cong(Nat, Nat, z => 2n+z, Bwk.Env.n(senv), n, hn)),
           Bwk.env.match.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{1n+n}},
             Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md)), mode.r1.ge2(md)), hk)))
    case Cd0.Code.split{+q, +a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.load(Mode.r(md)), By.Know.load(Mode.r(md))])
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.split{q, a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +se2 = Sl.Env.with(Sl.Exp.loads(2n, m, 0n), senv)
      +hs2 = env.with.simple(Sl.Exp.loads(2n, m, 0n), senv, {==}, hs)
      +hn2 : {Bwk.Env.n(se2) == 2n+n : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se2), 2n+Bwk.Env.n(senv), 2n+n, Bwk.env.with.n(Sl.Exp.loads(2n, m, 0n), senv), Equal.cong(Nat, Nat, z => 2n+z, Bwk.Env.n(senv), n, hn))
      +he2 : Bwk.EnvMatch(Fa.Env.levels(2n, n, fenv), kn2) = Bwk.env.match.loads(2n, n, fenv, kn, Mode.r(md), mode.r.ge1(md), he)
      +hge : Le(Nat.add(Mode.pick(md, Nms.n71(), Nms.n51()), csub), cost) = mode.split.ge(md, a, kn, csub)
      +hc2 : Le(2n, cost) =
        Li.lin([Mode.r(md), By.Atom.price(a, kn, Mode.r(md)), csub], Nil{}, Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n46()}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})
      +hct : Le(csub, cost) = Li.lin([Mode.pick(md, Nms.n71(), Nms.n51()), csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      mode.apart(md, x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3)), senv, ke, m, r, cost, hc2,
        _ => _ => mode.flat.with(md, Fa.Code.flat(d, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u), c3 => Fa.Split.code(q, x, n, c3), senv, ke, m, r, bs, cost,
          +bs2 => +u2 => ec0 =>
            mode.stuck.from(md, se2, ke, 1n+m, senv, ke, m, r, bs, bs2, u2, csub, cost,
              (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, r, bs, csub); code.walk(d, md, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u, se2, ke, 1n+m, r, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)), hct),
          +c0 => +bs2 => +u2 => ec0 =>
            mode.split.if(md, Fa.Code.needs_pair(c0, n, 8n), q, x, c0, bs2, u2, senv, ke, m, r, bs, csub, cost, hs,
              +q0 => (%ec0 : Mode.Bound(md, _, se2, ke, 1n+m, q0, bs, csub); code.walk(d, md, o, Fa.Env.levels(2n, n, fenv), 2n+n, bs, u, se2, ke, 1n+m, q0, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)), hge)))
    case Cd0.Code.unpair{+a, +d} hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +kn2 = By.Env.with(kn, [By.Know.loc(Mode.r(md)), By.Know.load(Mode.r(md)), By.Know.load(Mode.r(md))])
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn2, k, False{})
      +cost = By.Code.cost(Cd0.Code.unpair{a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      +se2 = Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv)
      +hs2 = env.with.simple(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv, {==}, hs)
      +hn2 : {Bwk.Env.n(se2) == 3n+n : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se2), 3n+Bwk.Env.n(senv), 3n+n, Bwk.env.with.n(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, senv), Equal.cong(Nat, Nat, z => 3n+z, Bwk.Env.n(senv), n, hn))
      +he1 = Bwk.env.match.push(fenv, kn, By.Know.loc(Mode.r(md)), Fa.Sym.atom{Fl.Atom.loc{n}}, he, mode.r1.ge2(md))
      +he2 : Bwk.EnvMatch(Fa.Env.levels(3n, n, fenv), kn2) =
        (%K.app.assoc(By.Know, kn, [By.Know.loc(Mode.r(md))], [By.Know.load(Mode.r(md)), By.Know.load(Mode.r(md))]) : Bwk.EnvMatch(Fa.Env.levels(2n, 1n+n, Fa.Env.level(fenv, n)), _);
         Bwk.env.match.loads(2n, 1n+n, Fa.Env.level(fenv, n), By.Env.with(kn, [By.Know.loc(Mode.r(md))]), Mode.r(md), mode.r.ge1(md), he1))
      +hge : Le(Nat.add(Mode.pick(md, Nms.n88(), Nms.n64()), csub), cost) = mode.unpair.ge(md, a, kn, csub)
      +hc2 : Le(2n, cost) =
        Li.lin([Mode.r(md), By.Atom.price(a, kn, Mode.r(md)), csub], Nil{}, Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n58()}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, {==})
      +hct : Le(csub, cost) = Li.lin([Mode.pick(md, Nms.n88(), Nms.n64()), csub, cost], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (hge, {==}))
      +hsub = code.walk(d, md, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u, se2, ke, 2n+m, r, kn2, k, False{}, hd_slim, hs2, hke, hn2, he2, hk)
      mode.apart(md, x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}), senv, ke, m, r, cost, hc2,
        _ => _ => mode.flat.with(md, Fa.Code.flat(d, o, Fa.Env.levels(3n, n, fenv), 3n+n, bs, u), c3 => Fl.Code.unpair{x, c3}, senv, ke, m, r, bs, cost,
          +bs2 => +u2 => ec0 => mode.stuck.from(md, se2, ke, 2n+m, senv, ke, m, r, bs, bs2, u2, csub, cost, (%ec0 : Mode.Bound(md, _, se2, ke, 2n+m, r, bs, csub); hsub), hct),
          +c0 => +bs2 => +u2 => ec0 =>
            +ex = Sl.Atom.exp(senv, x)
            +hex = atom.simple(senv, x, hs)
            +sub_ins = Bwk.Gen.c(Sl.Code.gen(c0, se2, ke, 2n+m))
            +sub = Cd.Ins.code(sub_ins, 2n+m, r)
            +d_ins : Nt.Ins = Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), sub_ins}
            +o_let = Cd.Ins.code(d_ins, 1n+m, r)
            +o_all = Cd.Ins.code(Sl.Ins.pair(ex, d_ins), m, r)
            +eg = Bwk.gen.with.c(Sl.Code.gen(c0, se2, ke, 2n+m), Fl.Split.room(), c => Sl.Ins.pair(ex, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), c}))
            mode.step(md, Fl.Code.unpair{x, c0}, c0, senv, se2, ke, m, 2n, r, bs, bs2, u2, 2n, Nms.n93(), Nms.n88(), Nms.n64(), csub, cost,
              (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), Sl.Ins.pair(ex, d_ins), eg) :
                Le(Rto.Out.top(Cd.Ins.code(_, m, r)), Nat.max(2n+m, Rto.Out.top(sub)));
               K.le.trans(Rto.Out.top(o_all), Nat.max(1n+m, Rto.Out.top(o_let)), Nat.max(2n+m, Rto.Out.top(sub)),
                 ins.fix1.top(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), d_ins, m, r, hex, hex),
                 As.max.le(1n+m, Rto.Out.top(o_let), Nat.max(2n+m, Rto.Out.top(sub)),
                   K.le.trans(1n+m, 2n+m, Nat.max(2n+m, Rto.Out.top(sub)), K.le.succ(1n+m, 1n+m, K.le.refl(1n+m)), As.max.l(2n+m, Rto.Out.top(sub))), exp.flag.put.top(m, 1n+m, sub)))),
              (%Equal.sym(Nt.Ins, Bwk.Gen.c(Sl.Code.gen(Fl.Code.unpair{x, c0}, senv, ke, m)), Sl.Ins.pair(ex, d_ins), eg) :
                Le(Rln.Out.w(Cd.Ins.code(_, m, r)), Nat.add(Nms.n93(), Rln.Out.w(sub)));
               Li.lin([Rln.Out.w(o_all), Rln.Out.w(o_let), Rln.Out.w(sub)],
                 [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n32()}, Li.Ex.v{2n}}}],
                 Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n93()}, Li.Ex.v{2n}}, {==},
                 (ins.fix1.w(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), d_ins, m, r, hex, hex), (exp.flag.put.w(m, 1n+m, sub), {==})))),
              (%ec0 : Mode.Bound(md, _, se2, ke, 2n+m, r, bs, csub); hsub), hge, {==}, {==}, {==})))
    case Cd0.Code.data{+a, +d} +hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn, k, late)
      +cost = By.Code.cost(Cd0.Code.data{a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      mode.test.go(md, x, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.data{x, c3}, Nt.Test.data{},
        senv, ke, m, r, csub, cost, hs,
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), By.Atom.price(a, kn, Mode.r(md)), csub], Nil{},
          Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==}),
        +c0 => Bwk.gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(senv, x), Sl.Exp.any(), c, Sl.Ins.stuck()}),
        +q => code.walk(d, md, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hd_slim, hs, hke, hn, he, hk))
    case Cd0.Code.rfl{+a, +d} +hd_slim:
      +x = Fa.Atom.flat(fenv, a)
      +csub = By.Code.cost(d, Mode.r(md), Mode.o(md), kn, k, late)
      +cost = By.Code.cost(Cd0.Code.rfl{a, d}, Mode.r(md), Mode.o(md), kn, k, late)
      mode.test.go(md, x, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(d, o, fenv, n, bs, u), c3 => Fl.Code.rfl{x, c3}, Nt.Test.rfl{},
        senv, ke, m, r, csub, cost, hs,
        Li.lin([By.Late(late, Mode.r(md), Mode.o(md)), By.Atom.price(a, kn, Mode.r(md)), csub], Nil{},
          Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, {==}),
        +c0 => Bwk.gen.with.c(Sl.Code.gen(c0, senv, ke, m), 0n, c => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(senv, x), Sl.Exp.any(), c, Sl.Ins.stuck()}),
        +q => code.walk(d, md, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hd_slim, hs, hke, hn, he, hk))
    case Cd0.Code.mat{+a, +j, +h, +m0} Tuple{hh_slim, hm_slim}:
      mode.mat(md, By.Atom.know(a, kn), Fa.Env.sym(fenv, a), j, bs, u, late,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, Mode.r(md), Mode.o(md), kn, k, late), By.Code.cost(m0, Mode.r(md), Mode.o(md), kn, k, late),
        hs, Bwk.env.sym.match(fenv, kn, a, he),
        +q => code.walk(h, md, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.walk(m0, md, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.more{+a, +h, +m0} Tuple{hh_slim, hm_slim}:
      mode.more(md, By.Atom.know(a, kn), Fa.Env.sym(fenv, a), bs, u,
        z => Fa.Code.flat(h, o, fenv, n, bs, u),
        bs2 => u2 => Fa.Code.flat(m0, o, fenv, n, bs2, u2),
        senv, ke, m, r, By.Code.cost(h, Mode.r(md), Mode.o(md), kn, k, late), By.Code.cost(m0, Mode.r(md), Mode.o(md), kn, k, late),
        hs, Bwk.env.sym.match(fenv, kn, a, he),
        +q => code.walk(h, md, o, fenv, n, bs, u, senv, ke, m, q, kn, k, late, hh_slim, hs, hke, hn, he, hk),
        +bs2 => +u2 => +q => code.walk(m0, md, o, fenv, n, bs2, u2, senv, ke, m, q, kn, k, late, hm_slim, hs, hke, hn, he, hk))
    case Cd0.Code.case{+a, +j, +nr, +h, +m0} Tuple{hlt, Tuple{hh_slim, hm_slim}}:
      +x = Fa.Atom.flat(fenv, a)
      +knh = By.Env.with(kn, By.Loads.know(nr, Mode.r(md)))
      +ch_cost = By.Code.cost(h, Mode.r(md), Mode.o(md), knh, k, False{})
      +cm_cost = By.Code.cost(m0, Mode.r(md), Mode.o(md), kn, k, False{})
      +cost = By.Code.cost(Cd0.Code.case{a, j, nr, h, m0}, Mode.r(md), Mode.o(md), kn, k, late)
      +se1 = Sl.Env.snoc(senv, Nt.Exp.loc{m})
      +hs1 = env.snoc.simple(senv, Nt.Exp.loc{m}, hs, {==})
      +hn1 : {Bwk.Env.n(se1) == 1n+n : Nat} =
        Equal.trans(Nat, Bwk.Env.n(se1), 1n+Bwk.Env.n(senv), 1n+n, Bwk.env.snoc.n(senv, Nt.Exp.loc{m}), Equal.cong(Nat, Nat, z => 1n+z, Bwk.Env.n(senv), n, hn))
      +he_h = Bwk.env.match.loads(nr, 1n+n, fenv, kn, Mode.r(md), mode.r.ge1(md), he)
      +hge : Le(Nat.add(Mode.pick(md, Nms.n146(), Nms.n106()), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(ch_cost, cm_cost))), cost) =
        mode.case.ge(md, a, j, nr, kn, ch_cost, cm_cost)
      +hc2 : Le(2n, cost) =
        Li.lin([Mode.r(md), By.Atom.price(a, kn, Mode.r(md)), By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost], Nil{}, Li.Ex.k{2n},
          Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n96()}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, {==}, {==})
      +hsum : Le(Nat.add(ch_cost, cm_cost), cost) =
        Li.lin([Mode.pick(md, Nms.n146(), Nms.n106()), By.Fields.cost(Nt.Special.of(j), nr, Mode.r(md)), By.Tree.cost(Sl.Tree.named(j)), ch_cost, cm_cost, cost],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}],
          Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (hge, {==}))
      +h_se_d = Sl.Env.with(Sl.Exp.locs(nr, 1n+m, Nil{}), se1)
      +h_hs_d = env.with.simple(Sl.Exp.locs(nr, 1n+m, Nil{}), se1, exp.locs.simple(nr, 1n+m, Nil{}, {==}), hs1)
      +h_hn_d : {Bwk.Env.n(h_se_d) == Nat.add(nr, 1n+n) : Nat} =
        Equal.trans(Nat, Bwk.Env.n(h_se_d), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), Bwk.Env.n(se1)), Nat.add(nr, 1n+n),
          Bwk.env.with.n(Sl.Exp.locs(nr, 1n+m, Nil{}), se1),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), Bwk.Env.n(se1)), Nat.add(nr, Bwk.Env.n(se1)), Nat.add(nr, 1n+n),
            Equal.cong(Nat, Nat, z => Nat.add(z, Bwk.Env.n(se1)), List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), nr,
              Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Exp.locs(nr, 1n+m, Nil{})), Nat.add(nr, 0n), nr, exp.locs.len(nr, 1n+m, Nil{}), K.add.zero(nr))),
            Equal.cong(Nat, Nat, z => Nat.add(nr, z), Bwk.Env.n(se1), 1n+n, hn1)))
      mode.apart(md, x, bs, u,
        z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
          bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
          ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}}),
        senv, ke, m, r, cost, hc2,
        _ => _ => mode.flat.or(md, Fa.Code.flat(h, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u),
          bs2 => u2 => Fa.Code.flat(m0, o, fenv, 1n+n, bs2, u2),
          ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, j, nr, ch, Fl.Code.stuck{}, cm}},
          h_se_d, 1n+m, se1, 1n+m, senv, ke, m, r, bs, ch_cost, cm_cost, cost,
          +q => code.walk(h, md, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u, h_se_d, ke, 1n+m, q, knh, k, False{}, hh_slim, h_hs_d, hke, h_hn_d, he_h, hk),
          +bs1 => +u1 => +q => code.walk(m0, md, o, fenv, 1n+n, bs1, u1, se1, ke, 1n+m, q, kn, k, False{}, hm_slim, hs1, hke, hn1, he, hk),
          hsum,
          +bs1 => +u1 => +bs2 => +u2 => +c1 => +c2 => +ec1 => _ => h1f => h2f =>
            mode.case.wrap(md, x, j, nr, n, c1, c2, senv, h_se_d, ke, m, r, bs, bs1, u1, bs2, u2, ch_cost, cm_cost, cost, hs, hn, hge,
              +q => mode.arm.gen(md, Sl.Tree.of(j, nr), Nt.Special.of(j), nr, j, n, m, se1, ke, c1, bs, bs1, u1, ch_cost, {==}, hs1, hn1, hlt,
                +se2 => +m2 => +q0 => +hs2 => +hn2 =>
                  (%ec1 : Mode.Bound(md, _, se2, ke, m2, q0, bs, ch_cost);
                   code.walk(h, md, o, Fa.Env.levels(nr, 1n+n, fenv), Nat.add(nr, 1n+n), bs, u, se2, ke, m2, q0, knh, k, False{}, hh_slim, hs2, hke, hn2, he_h, hk)), q),
              h1f(Cd.Out{0, 1n+m, Nil{}}), h2f(r))))
    case Cd0.Code.cut{+as, +d} hd_slim:
      code.walk(d, md, o, Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), n, bs, u, senv, ke, m, r, By.Atoms.know(as, kn), k, late,
        hd_slim, hs, hke, hn, Bwk.env.match.cut(as, fenv, kn, he), hk)

def code.self_top(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hslim: By.Slim(c), +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hn: {Bwk.Env.n(senv) == n : Nat}, +he: Bwk.EnvMatch(fenv, kn), +hk: Le(2n, k)) ->
  SelfTopBound(Bwk.Flat.c(Fa.Code.flat(c, o, fenv, n, bs, u)), senv, ke, m, r, By.Code.cost(c, 5n, 5n, kn, k, late)):
  code.walk(c, Mode.top{}, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hslim, hs, hke, hn, he, hk)

def code.both(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +senv: Sl.Env, +ke: Nt.Exp, +m: Nat, +r: Cd.Out, +kn: List<&2, By.Know>, +k: Nat, +late: Bool,
  +hsl: By.Slim(c), +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool},
  +hn: {Bwk.Env.n(senv) == n : Nat}, +he: Bwk.EnvMatch(fenv, kn), +hk: Le(2n, k)) ->
  BothBound(Fa.Code.flat(c, o, fenv, n, bs, u), senv, ke, m, r, bs, By.Code.cost(c, 1n, 2n, kn, k, late)):
  code.walk(c, Mode.both{}, o, fenv, n, bs, u, senv, ke, m, r, kn, k, late, hsl, hs, hke, hn, he, hk)

# Section 4: Small sides (Fixed.blocks, Def.call, Def.value)
# ----------------------------------------------------------

def fun.len.by_rln(+f: Nt.Fun, +n: Nat, h: Le(Rln.Fun.w(f), n)) -> Le(Rln.Body.len(Cd.Fun.body(f)), n):
  K.le.trans(Rln.Body.len(Cd.Fun.body(f)), Rln.Fun.w(f), n, Rln.fun.w.le(f), h)

def fun.top.by_rto(+f: Nt.Fun, +n: Nat, h: Le(Rto.Fun.top(f), n)) -> Le(Rto.Body.top(Cd.Fun.body(f)), n):
  K.le.trans(Rto.Body.top(Cd.Fun.body(f)), Rto.Fun.top(f), n, Rto.fun.body.top(f), h)

def fixed.w0(+k: List<&2, Word(8n)>) -> Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, False{})))), Nms.n600()):
  fun.len.by_rln(Sl.Block.fun(Fa.Block.pap(k, False{})), Nms.n600(), {==})

def fixed.w1(+k: List<&2, Word(8n)>) -> Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, True{})))), Nms.n600()):
  fun.len.by_rln(Sl.Block.fun(Fa.Block.pap(k, True{})), Nms.n600(), {==})

def fixed.w2(+k: List<&2, Word(8n)>) -> Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}))), Nms.n48()):
  fun.len.by_rln(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}), Nms.n48(), {==})

def fixed.w.of(+a: Nat, +b: Nat, +c: Nat, ha: Le(a, Nms.n600()), hb: Le(b, Nms.n600()), hc: Le(c, Nms.n48())) ->
  Le(Nat.add(a, Nat.add(b, Nat.add(c, 0n))), Nms.n1248()):
  Li.lin([a, b, c],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n600()}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{Nms.n600()}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{Nms.n48()}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}}, Li.Ex.k{Nms.n1248()}, {==},
    (ha, (hb, (hc, {==}))))

def fixed.blocks.eq(+k: List<&2, Word(8n)>) ->
  {Ws.Fixed.blocks(k) == [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}] : List<&2, Fl.Block>}:
  {==}

def blocks.w.three(+b0: Fl.Block, +b1: Fl.Block, +b2: Fl.Block,
  h0: Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b0))), Nms.n600()),
  h1: Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b1))), Nms.n600()),
  h2: Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b2))), Nms.n48())) ->
  Le(Blocks.w([b0, b1, b2]), Nms.n1248()):
  fixed.w.of(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b0))), Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b1))), Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b2))), h0, h1, h2)

def fixed.w(+k: List<&2, Word(8n)>) -> Le(Blocks.w(Ws.Fixed.blocks(k)), Nms.n1248()):
  %Equal.sym(List<&2, Fl.Block>, Ws.Fixed.blocks(k),
    [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
    fixed.blocks.eq(k)) : Le(Blocks.w(_), Nms.n1248())
  blocks.w.three(Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}),
    Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}},
    fixed.w0(k), fixed.w1(k), fixed.w2(k))

def fixed.top0(+k: List<&2, Word(8n)>) -> Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, False{})))), Nms.n16()):
  fun.top.by_rto(Sl.Block.fun(Fa.Block.pap(k, False{})), Nms.n16(), {==})

def fixed.top1(+k: List<&2, Word(8n)>) -> Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fa.Block.pap(k, True{})))), Nms.n16()):
  fun.top.by_rto(Sl.Block.fun(Fa.Block.pap(k, True{})), Nms.n16(), {==})

def fixed.top2(+k: List<&2, Word(8n)>) -> Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}))), Nms.n16()):
  fun.top.by_rto(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}), Nms.n16(), {==})

def blocks.top.three(+b0: Fl.Block, +b1: Fl.Block, +b2: Fl.Block,
  h0: Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b0))), Nms.n16()),
  h1: Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b1))), Nms.n16()),
  h2: Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b2))), Nms.n16())) ->
  Le(Blocks.top0([b0, b1, b2]), Nms.n16()):
  As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b0))),
    Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b1))), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n)), Nms.n16(), h0,
    As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b1))), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n), Nms.n16(), h1,
      As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b2))), 0n, Nms.n16(), h2, {==})))

def fixed.top(+k: List<&2, Word(8n)>) -> Le(Blocks.top0(Ws.Fixed.blocks(k)), Nms.n16()):
  %Equal.sym(List<&2, Fl.Block>, Ws.Fixed.blocks(k),
    [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
    fixed.blocks.eq(k)) : Le(Blocks.top0(_), Nms.n16())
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
      Li.lin([List.length(&2, Fl.Atom, Fa.Args.zip(ds2, xs2)), List.length(&2, Fl.Atom, xs2)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}],
        Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (args.zip.len(ds2, xs2), {==}))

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
  Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
     Nat.add(Nms.n20(), Nat.mul(Nms.n62(), List.length(&2, Fl.Atom, xs)))):
  +zs = Fa.Args.zip(ds, xs)
  +h1 : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
           Nat.add(Nat.mul(Nms.n31(), List.length(&2, Fl.Atom, zs)), Nat.add(Nms.n20(), 0n))) =
    atoms.list.w(zs, n, senv, ke, m, Cd.Out{0, m, Nil{}}, Nms.n20(), hs, ListCont.jump{Nt.Fn.tree(k), Nil{}},
      +p => +n2 => +se2 => +m2 => +hs2 =>
        jump.put.w([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(k)}, 0n, m2, Cd.Out{0, m, Nil{}},
          K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
  Li.lin([Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
          List.length(&2, Fl.Atom, zs), List.length(&2, Fl.Atom, xs)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nms.n31(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.k{0n}}}},
     Li.Hy{Nms.n31(), Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n62(), Li.Ex.v{2n}}}, {==}, (h1, (args.zip.len(ds, xs), {==})))

def args.code.top(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, +senv: Sl.Env, +ke: Nt.Exp, +m: Nat,
  +hs: {ExpsSimple(Env.es(senv)) == True{} : Bool}, +hke: {Simple(ke) == True{} : Bool}) ->
  Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
     Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs))))):
  +zs = Fa.Args.zip(ds, xs)
  +h1 : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
           Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m)) =
    atoms.list.top(zs, n, senv, ke, m, Cd.Out{0, m, Nil{}}, 2n, hs, ListCont.jump{Nt.Fn.tree(k), Nil{}},
      +p => +n2 => +se2 => +m2 => +hs2 =>
        jump.put.top([Sl.Atom.exp(se2, p), ke], Cd.Word32.fn{Nt.Fn.tree(k)}, 0n, m2, Cd.Out{0, m, Nil{}},
          K.and.i(Simple(Sl.Atom.exp(se2, p)), Simple(ke) && True{}, atom.simple(se2, p, hs2), K.and.i(Simple(ke), True{}, hke, {==}))))
  K.le.trans(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(Sl.Code.gen(Fa.Args.code(k, ds, xs, n), senv, ke, m)), m, Cd.Out{0, m, Nil{}})),
    Nat.max(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m),
    Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs)))), h1,
    As.max.le(Nat.add(Nat.add(List.length(&2, Fl.Atom, zs), 2n), m), m,
      Nat.add(2n, Nat.add(m, Nat.mul(4n, List.length(&2, Fl.Atom, xs)))),
      Li.lin([m, List.length(&2, Fl.Atom, zs), List.length(&2, Fl.Atom, xs)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}, Li.Ex.v{0n}},
        Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, {==}, (args.zip.len(ds, xs), {==})),
      Li.lin([m, List.length(&2, Fl.Atom, xs)], Nil{},
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, {==}, {==})))

def call.fun.both(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), Nms.n18())) ->
  K.P2(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(Nms.n143(), Nat.mul(Nms.n70(), List.length(&2, Bool, qs)))),
       Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nms.n328())):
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
  +hw1 : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(Nms.n20(), Nat.mul(Nms.n62(), n))) =
    (%atoms.levels.len(n, 0n) : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(Nms.n20(), Nat.mul(Nms.n62(), _)));
     args.code.w(k, ds, xs, n, senv, ke, nw, hs, {==}))
  +ht0 = gen.fun.top(g, Nt.Fn.call(k), nw)
  +ht1 : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, n)))) =
    (%atoms.levels.len(n, 0n) : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, _))));
     args.code.top(k, ds, xs, n, senv, ke, nw, hs, {==}))
  +ht_body : Le(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), Nms.n328()) =
    K.le.trans(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))),
      Nat.max(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), Nms.n328(), ht0,
      As.max.le(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nms.n328(),
        Li.lin([j], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n18()}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.k{Nms.n328()}, {==}, (few, {==})),
        Li.lin([Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), j],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}},
           Li.Hy{5n, Li.Ex.v{1n}, Li.Ex.k{Nms.n18()}}],
          Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}, {==}, (ht1, (few, {==})))))
  (Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), j],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}}},
      Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n62(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{Nms.n143()}, Li.Ex.mul{Nms.n70(), Li.Ex.v{2n}}}, {==}, (hw0, (hw1, {==}))),
   As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.call(k), nw))), 0n, Nms.n328(), ht_body, {==}))

def val.last.both(+d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +hi: Le(i, Nms.n18())) ->
  K.P2(Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), Nat.add(Nms.n97(), Nat.mul(8n, i))),
       Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), Nms.n328())):
  +nw = Sl.Fun.words(d)
  +hnw = Bwk.fun.words.le4(d)
  +senv = Sl.Env.of(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n))
  +ke : Nt.Exp = Nt.Exp.loc{2n}
  +hi_le : Le(Nat.add(1n+i, 1n), Nms.n1000()) =
    Li.lin([i], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n18()}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (hi, {==}))
  +hs = env.of.simple(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(1n+i, Nt.Exp.loc{1n}, 0n, 1n, {==}, hi_le))
  +xs = Fa.Vals.atoms(i)
  +es : List<&2, Nt.Exp> = List.append(&2, Nt.Exp, Sl.Atom.exps(senv, xs), [ke])
  +hes = exps.simple.app(Sl.Atom.exps(senv, xs), [ke], atoms.simple(senv, xs, hs), {==})
  +elen : {List.length(&2, Nt.Exp, es) == 2n+i : Nat} =
    Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n), 2n+i,
      K.len.app(Nt.Exp, Sl.Atom.exps(senv, xs), [ke]),
      Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n), Nat.add(1n+i, 1n), 2n+i,
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), 1n+i,
          Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, xs)), List.length(&2, Fl.Atom, xs), 1n+i, Bwk.atom.exps.len(senv, xs), vals.atoms.len(i))),
        K.add.comm(1n+i, 1n)))
  +g = Sl.Code.gen(Fl.Code.jump{Nt.Fn.call(k), xs}, senv, ke, nw)
  +hw0 = gen.fun.w(g, Nt.Fn.value(k, i), nw)
  +hw1 : Le(Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.add(4n, Nat.add(Nat.mul(8n, 2n+i), 0n))) =
    (%elen : Le(Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.add(4n, Nat.add(Nat.mul(8n, _), 0n)));
     jump.put.w(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes))
  +ht0 = gen.fun.top(g, Nt.Fn.value(k, i), nw)
  +ht1 = jump.put.top(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}, hes)
  (Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))), Rln.Out.w(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), nw, i],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{2n}}, Li.Ex.v{1n}}}},
      Li.Hy{8n, Li.Ex.v{2n}, Li.Ex.k{4n}},
      Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}, Li.Ex.k{0n}}}}],
     Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, {==}, (hw0, (hnw, (hw1, {==})))),
   K.le.trans(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))),
     Nat.max(2n+nw, Rto.Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}}))), Nms.n328(), ht0,
     As.max.le(2n+nw, Rto.Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nms.n328(),
       Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{Nms.n328()}, {==}, (hnw, {==})),
       K.le.trans(Rto.Out.top(Cd.Jump.put(es, Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nw, Cd.Out{0, nw, Nil{}})), Nat.max(2n+nw, nw), Nms.n328(), ht1,
         As.max.le(2n+nw, nw, Nms.n328(),
           Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{Nms.n328()}, {==}, (hnw, {==})),
           Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}, {==}, (hnw, {==})))))))

def val.mid.both(+d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +hi: Le(i, Nms.n17())) ->
  K.P2(Le(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))), Nms.n1213()),
       Le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))), Nms.n328())):
  +nw = Sl.Fun.words(d)
  +hnw = Bwk.fun.words.le4(d)
  +senv = Sl.Env.of(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n))
  +ke : Nt.Exp = Nt.Exp.loc{2n}
  +hi_le : Le(Nat.add(1n+i, 1n), Nms.n1000()) =
    Li.lin([i], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n17()}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{1n}}, Li.Ex.k{Nms.n1000()}, {==}, (hi, {==}))
  +hs = env.of.simple(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n), held.env.simple(1n+i, Nt.Exp.loc{1n}, 0n, 1n, {==}, hi_le))
  +xs = Fa.Vals.atoms(i)
  +g = Sl.Code.gen(Fa.Args.code(k, all, xs, 1n+i), senv, ke, nw)
  +hw0 = gen.fun.w(g, Nt.Fn.value(k, i), nw)
  +hw1 : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(Nms.n20(), Nat.mul(Nms.n62(), 1n+i))) =
    (%vals.atoms.len(i) : Le(Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(Nms.n20(), Nat.mul(Nms.n62(), _)));
     args.code.w(k, all, xs, 1n+i, senv, ke, nw, hs, {==}))
  +ht0 = gen.fun.top(g, Nt.Fn.value(k, i), nw)
  +ht1 : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, 1n+i)))) =
    (%vals.atoms.len(i) : Le(Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nat.add(2n, Nat.add(nw, Nat.mul(4n, _))));
     args.code.top(k, all, xs, 1n+i, senv, ke, nw, hs, {==}))
  (Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))), Rln.Out.w(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), nw, i],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n45()}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{2n}}, Li.Ex.v{1n}}}},
      Li.Hy{8n, Li.Ex.v{2n}, Li.Ex.k{4n}},
      Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nms.n20()}, Li.Ex.mul{Nms.n62(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}},
      Li.Hy{Nms.n62(), Li.Ex.v{3n}, Li.Ex.k{Nms.n17()}}],
     Li.Ex.v{0n}, Li.Ex.k{Nms.n1213()}, {==}, (hw0, (hnw, (hw1, (hi, {==}))))),
   K.le.trans(Rto.Body.top(Cd.Fun.body(Sl.Gen.fun(g, Nt.Fn.value(k, i), nw))),
     Nat.max(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}}))), Nms.n328(), ht0,
     As.max.le(2n+nw, Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), Nms.n328(),
       Li.lin([nw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{Nms.n328()}, {==}, (hnw, {==})),
       Li.lin([Rto.Out.top(Cd.Ins.code(Bwk.Gen.c(g), nw, Cd.Out{0, nw, Nil{}})), nw, i],
         [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}},
          Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{4n}}, Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.k{Nms.n17()}}],
         Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}, {==}, (ht1, (hnw, (hi, {==})))))))

def vals.blocks.both(rest: List<&2, Bool>, +d: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +j: Nat,
  +eqj: {Nat.add(i, List.length(&2, Bool, rest)) == j : Nat}, +hj: Le(j, Nms.n18())) ->
  K.P2(Le(Blocks.w(Fa.Vals.blocks(Con{d, rest}, k, i, all)), Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, j)), Nat.mul(Nms.n1213(), List.length(&2, Bool, rest)))),
       Le(Blocks.top0(Fa.Vals.blocks(Con{d, rest}, k, i, all)), Nms.n328())):
  match rest eqj:
    case Nil{} e0:
      +ei : {i == j : Nat} = Equal.trans(Nat, i, Nat.add(i, 0n), j, Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), e0)
      +hlast = val.last.both(d, k, i, (%Equal.sym(Nat, i, j, ei) : Le(_, Nms.n18()); hj))
      +w_last = Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}})))
      +t_last = Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}})))
      +hw = K.p2.fst(Le(w_last, Nat.add(Nms.n97(), Nat.mul(8n, i))), Le(t_last, Nms.n328()), hlast)
      +ht = K.p2.snd(Le(w_last, Nat.add(Nms.n97(), Nat.mul(8n, i))), Le(t_last, Nms.n328()), hlast)
      (%ei :
         K.P2(Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n),
                 Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, _)), 0n)),
              Le(Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n), Nms.n328()));
       (Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), i],
          [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{1n}}}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, Li.Ex.k{0n}}, {==}, (hw, {==})),
        As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}))), 0n, Nms.n328(), ht, {==})))
    case Con{+d2, +r2} e1:
      +e_next : {Nat.add(1n+i, List.length(&2, Bool, r2)) == j : Nat} =
        Equal.trans(Nat, Nat.add(1n+i, List.length(&2, Bool, r2)), Nat.add(i, 1n+List.length(&2, Bool, r2)), j,
          Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, Bool, r2)), 1n+Nat.add(i, List.length(&2, Bool, r2)), K.add.succ(i, List.length(&2, Bool, r2))), e1)
      +hi17 : Le(i, Nms.n17()) =
        Li.lin([i, List.length(&2, Bool, r2), j],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{Nms.n18()}}],
          Li.Ex.v{0n}, Li.Ex.k{Nms.n17()}, {==}, (Li.eq.le(Nat.add(i, 1n+List.length(&2, Bool, r2)), j, e1), (hj, {==})))
      +b_mid = Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))
      +h1 = val.mid.both(d, k, i, all, hi17)
      +hw1 = K.p2.fst(Le(Rln.Body.len(b_mid), Nms.n1213()), Le(Rto.Body.top(b_mid), Nms.n328()), h1)
      +ht1 = K.p2.snd(Le(Rln.Body.len(b_mid), Nms.n1213()), Le(Rto.Body.top(b_mid), Nms.n328()), h1)
      +h2 = vals.blocks.both(r2, d2, k, 1n+i, all, j, e_next, hj)
      +hw2 = K.p2.fst(Le(Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, j)), Nat.mul(Nms.n1213(), List.length(&2, Bool, r2)))), Le(Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nms.n328()), h2)
      +ht2 = K.p2.snd(Le(Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, j)), Nat.mul(Nms.n1213(), List.length(&2, Bool, r2)))), Le(Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nms.n328()), h2)
      (Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))),
               Blocks.w(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), j, List.length(&2, Bool, r2)],
         [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n1213()}},
          Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n1213(), Li.Ex.v{3n}}}}],
         Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n1213(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}},
         {==}, (hw1, (hw2, {==}))),
       As.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, all, Fa.Vals.atoms(i), 1n+i)}))),
         Blocks.top0(Fa.Vals.blocks(Con{d2, r2}, k, 1n+i, all)), Nms.n328(), ht1, ht2))

def sides.fun.both(+ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), Nms.n18())) ->
  K.P2(Le(Nat.add(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Blocks.w(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c}))),
          Nat.mul(4n, Nat.add(Nms.n1060(), Nat.mul(Nms.n279(), List.length(&2, Bool, qs))))),
       K.P2(Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nms.n328()),
            Le(Blocks.top0(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nms.n328()))):
  +hc = call.fun.both(ns, k, dead, c, qs, few)
  +hcw = K.p2.fst(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(Nms.n143(), Nat.mul(Nms.n70(), List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nms.n328()), hc)
  +hct = K.p2.snd(Le(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nat.add(Nms.n143(), Nat.mul(Nms.n70(), List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Nms.n328()), hc)
  +hv = vals.blocks.both(qs, dead, k, 0n, Con{dead, qs}, List.length(&2, Bool, qs), {==}, few)
  +hvw = K.p2.fst(Le(Blocks.w(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, List.length(&2, Bool, qs))), Nat.mul(Nms.n1213(), List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nms.n328()), hv)
  +hvt = K.p2.snd(Le(Blocks.w(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nat.add(Nat.add(Nms.n97(), Nat.mul(8n, List.length(&2, Bool, qs))), Nat.mul(Nms.n1213(), List.length(&2, Bool, qs)))), Le(Blocks.top0(Fa.Vals.blocks(Con{dead, qs}, k, 0n, Con{dead, qs})), Nms.n328()), hv)
  (Li.lin([Blocks.w(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, c})), Blocks.w(Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, c})), List.length(&2, Bool, qs)],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n143()}, Li.Ex.mul{Nms.n70(), Li.Ex.v{2n}}}},
      Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n97()}, Li.Ex.mul{8n, Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n1213(), Li.Ex.v{2n}}}},
      Li.Hy{Nms.n175(), Li.Ex.v{2n}, Li.Ex.k{Nms.n18()}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n1060()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{2n}}}}, {==}, (hcw, (hvw, (few, {==})))),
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
  Le(Nat.add(Nms.n320(), Nat.add(Nat.add(Pc.Path.pay(path, Te.count(v), z), 0n), Pc.Cost(Main(sg, k, v, Args()), z, [By.Know.nil{}, Two(), Two()], 2n, False{}))),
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
  +h : Le(Nat.add(Nms.n320(), Nat.add(Nat.add(x, 0n), Nat.add(u, c))), Nat.add(w, Pc.Pot(Args(), Some{k}, path, s, z))) =
    Te.term(sg, v, Nil{}, Some{k}, None{}, Args(), path, False{}, z, True{})({==}, path.any(path, k), {==})(By.Know.nil{}, Two(), Two(), 2n, False{}, ((env.nil(s, z), b), ((two.most(path, z), {==}), {==})))
  %code.of(o) : Le(Nat.add(Nms.n320(), Nat.add(Nat.add(x, 0n), Pc.Cost(_, z, [By.Know.nil{}, Two(), Two()], 2n, False{}))), Nat.add(w, r))
  Li.lin([x, u, c, w, r],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
    Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==},
    (pot.any(path, k, s, z, Nat.add(Nms.n320(), Nat.add(Nat.add(x, 0n), Nat.add(u, c))), w, h), {==}))

def run.main(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  Le(Nat.add(Nms.n320(), Pc.Cost(Main(sg, k, v, Nil{}), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})),
     Nat.add(Pc.Room(v), Pc.Size.pick(z, Nms.n396(), Nms.n406(), Nms.n534()))):
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
  +s = Pc.Out.needs(o)
  +u = Pc.Cost(Pc.Out.of(False{}, o), z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +c = Pc.Charge(s)
  +w = Pc.Room(v)
  +r = Pc.Size.pick(z, Nms.n396(), Nms.n406(), Nms.n534())
  +t = nil.list(z)
  +a = K.p2.fst(Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n), Pc.Is.list(By.Know.nil{}, z), t)
  +b = K.p2.snd(Le(By.Price(By.Know.nil{}, Pc.Size.r(z)), 8n), Pc.Is.list(By.Know.nil{}, z), t)
  %code.of(o) : Le(Nat.add(Nms.n320(), Pc.Cost(_, z, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})), Nat.add(w, r))
  Li.lin([u, c, w, r],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
    Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==},
    (Te.term(sg, v, Nil{}, Some{k}, None{}, Nil{}, False{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, ((env.nil(s, z), b), ((a, {==}), {==}))), {==}))

def Rest(r: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match r:
    case Some{Con{_, ds}}:
      Fc.Flags.take(Nms.n18(), ds)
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

def some.sum(+b: Nat, +eb: Le(Nms.n4995(), b), +i: Nat, +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(Nat.mul(Nms.n278(), i), 0n), x1)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n494())),
  h2: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(Nat.mul(Nms.n273(), i), 0n), x2)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n528())),
  h3: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(Nat.mul(12n, i), 0n), x3)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n419())),
  +some: Le(1n+j, i), +few: Le(j, Nms.n18()), +ht: Le(3n, t)) ->
  Le(Nat.add(Nat.add(Nms.n1372(), Nat.mul(Nms.n279(), j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, Nat.add(Nms.n1372(), Nat.mul(Nms.n279(), j)), 2n, x1, x2, x3, Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n))),
    Li.lin([i, x1, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n278(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n494()}}}, Li.Hy{Nms.n278(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{Nms.n18()}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nms.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, {==}, (h1, (some, (few, (ht, {==}))))),
    Li.lin([i, x2, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n273(), Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n528()}}}, Li.Hy{Nms.n273(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{6n, Li.Ex.v{3n}, Li.Ex.k{Nms.n18()}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nms.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{Nms.n123()}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, (some, (few, (ht, {==}))))),
    Li.lin([i, x3, n, j, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n419()}}}, Li.Hy{12n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Hy{Nms.n267(), Li.Ex.v{3n}, Li.Ex.k{Nms.n18()}}, Li.Hy{1n, Li.Ex.k{Nms.n4995()}, Li.Ex.v{6n}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, (some, (few, (eb, (ht, {==})))))))

def none.sum(+b: Nat, +eb: Le(Nms.n4995(), b), +j: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(0n, 0n), x1)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n246())),
  h2: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(0n, 0n), x2)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n261())),
  h3: Le(Nat.add(Nms.n320(), Nat.add(Nat.add(0n, 0n), x3)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n407())),
  +zero: Le(j, 0n), +ht: Le(3n, t)) ->
  Le(Nat.add(Nat.add(Nms.n1372(), Nat.mul(Nms.n279(), j)), Kt.Cost(b, 2n, x1, x2, x3)), Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, Nat.add(Nms.n1372(), Nat.mul(Nms.n279(), j)), 2n, x1, x2, x3, Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n))),
    Li.lin([x1, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n246()}}}, Li.Hy{Nms.n279(), Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nms.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, (h1, (zero, (ht, {==})))),
    Li.lin([x2, n, j, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n261()}}}, Li.Hy{Nms.n279(), Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nms.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nms.n123()}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, (zero, (ht, {==})))),
    Li.lin([x3, n, j, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n407()}}}, Li.Hy{Nms.n279(), Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.k{Nms.n4995()}, Li.Ex.v{5n}}, Li.Hy{Nms.n64(), Li.Ex.k{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, (zero, (eb, (ht, {==}))))))

def run.sum(+b: Nat, +l: Nat, +t: Nat, +n: Nat, +x1: Nat, +x2: Nat, +x3: Nat,
  h1: Le(Nat.add(Nms.n320(), x1), Nat.add(Nat.mul(Nms.n64(), n), Nms.n396())),
  h2: Le(Nat.add(Nms.n320(), x2), Nat.add(Nat.mul(Nms.n64(), n), Nms.n406())),
  h3: Le(Nat.add(Nms.n320(), x3), Nat.add(Nat.mul(Nms.n64(), n), Nms.n534()))) ->
  Le(Nat.add(0n, Kt.Cost(b, 1n, x1, x2, x3)), Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n)))):
  Kt.with.any(b, 0n, 1n, x1, x2, x3, Nat.mul(Nms.n64(), Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(t, n)), 3n))),
    Li.lin([x1, n, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n396()}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{Nms.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, (h1, {==})),
    Li.lin([x2, n, l, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n406()}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{Nms.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nms.n123()}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h2, {==})),
    Li.lin([x3, n, l, t, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n534()}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{Nms.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{1n}}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{Nms.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}}, {==}, (h3, {==})))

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
      +x = Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b)))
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
      +x = Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b)))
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
       Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Flat.blocks(r, f, n, then))), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)))):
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
            Equal.trans(Nat, Blocks.top0(Fa.Blocks.rev(bs, Nil{})), Nat.max(Blocks.top0(bs), 0n), Blocks.top0(bs), blocks.top0.rev.eq(bs, Nil{}), Mx.max.zero(Blocks.top0(bs)))))
      +hw : Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{})))),
               Nat.add(Nat.mul(4n, fc), tw)) =
        (%Equal.sym(Nat, Blocks.w(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.add(Blocks.w(then), Blocks.w(bs)), ebw) :
          Le(Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), _), Nat.add(Nat.mul(4n, fc), tw));
         Li.lin([Rln.Body.len(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.w(bs), Blocks.w(then), fc, tw],
           [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.k{0n}}},
            Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}],
           Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (hbw, (htw, {==}))))
      +hbt2 : Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, Nms.n5256())) =
        (%Mx.max.zero(Nat.add(fc, Nms.n5256())) :
          Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), _); hbt)
      +h1 : Le(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))), Nat.add(fc, Nms.n5256())) =
        K.le.trans(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))),
          Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, Nms.n5256()),
          Li.lin([Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))],
            [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==},
            (As.max.l(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs)), {==})), hbt2)
      +h2 : Le(Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.add(fc, Nms.n5256())) =
        K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs)),
          Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))), Nat.add(fc, Nms.n5256()),
          Li.lin([Blocks.top0(bs), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs))],
            [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==},
            (As.max.r(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(bs)), {==})), hbt2)
      +ht : Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))))),
               Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt))) =
        (%Equal.sym(Nat, Blocks.top0(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.max(Blocks.top0(then), Blocks.top0(bs)), ebt) :
          Le(Nat.mul(Nms.n16(), Nat.max(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), _)), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)));
         mul16.max.le(Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c}))), Nat.max(Blocks.top0(then), Blocks.top0(bs)), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)),
           K.le.trans(Nat.mul(Nms.n16(), Rto.Body.top(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})))), Nat.add(fc, Nms.n5256()), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)), h1, As.max.l(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt))),
           mul16.max.le(Blocks.top0(then), Blocks.top0(bs), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)),
             K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(then)), Nat.mul(Nms.n16(), tt), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)),
               Li.lin([Blocks.top0(then), tt], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}, {==}, (htt, {==})),
               As.max.r(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt))),
             K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(bs)), Nat.add(fc, Nms.n5256()), Nat.max(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt)), h2, As.max.l(Nat.add(fc, Nms.n5256()), Nat.mul(Nms.n16(), tt))))))
      (hw, ht)

def tree.side.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  K.P2(Le(Blocks.w(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))})),
          Nat.add(Nat.mul(4n, By.Main.cost(Def.fun(sg, k, v), Two(), 2n)), Nms.n1248())),
       Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}))),
          Nat.add(By.Main.cost(Def.fun(sg, k, v), Two(), 2n), Nms.n5256()))):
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
  +he : Bwk.EnvMatch(fenv, kn) = Bwk.env.of.match([Fl.Atom.loc{0n}], kn, ({==}, Unit{}))
  +hfb = code.both(cw, o, fenv, 1n, Nil{}, 4n, senv, ke, 2n, Cd.Out{0, 2n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hft = code.self_top(cw, o, fenv, 1n, Nil{}, 4n, senv, ke, 2n, Cd.Out{0, 2n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hblk = block.both(cw, o, Nt.Fn.tree(k), Fl.Way.run{}, 1n, fenv, 1n, Nil{}, 4n, senv, ke, 2n, kn, 2n, x1, x2, x3, {==}, {==}, {==}, {==}, {==}, hfb, hft)
  +hres = flat.blocks.both(Fa.Code.flat(cw, o, fenv, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, Ws.Fixed.blocks(k), mc, Nms.n1248(), Nms.n16(), hblk, fixed.w(k), fixed.top(k))
  +tbs = Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw})
  +hw = K.p2.fst(Le(Blocks.w(tbs), Nat.add(Nat.mul(4n, mc), Nms.n1248())), Le(Nat.mul(Nms.n16(), Blocks.top0(tbs)), Nat.max(Nat.add(mc, Nms.n5256()), Nms.n256())), hres)
  +ht = K.p2.snd(Le(Blocks.w(tbs), Nat.add(Nat.mul(4n, mc), Nms.n1248())), Le(Nat.mul(Nms.n16(), Blocks.top0(tbs)), Nat.max(Nat.add(mc, Nms.n5256()), Nms.n256())), hres)
  %main.cost.with(fd, c0, Two(), 2n) :
    K.P2(Le(Blocks.w(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw})), Nat.add(Nat.mul(4n, _), Nms.n1248())),
         Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw}))), Nat.add(_, Nms.n5256())))
  (hw, K.le.trans(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.tree(ns, Cd0.Def.fun{k, dead, cw}))), Nat.max(Nat.add(mc, Nms.n5256()), Nms.n256()), Nat.add(mc, Nms.n5256()), ht,
    As.max.le(Nat.add(mc, Nms.n5256()), Nms.n256(), Nat.add(mc, Nms.n5256()), K.le.refl(Nat.add(mc, Nms.n5256())),
      Li.lin([mc], Nil{}, Li.Ex.k{Nms.n256()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n5256()}}, {==}, {==}))))

def run.side.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  K.P2(Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, Who.Code.with(fd, Def.run(sg, k, v))})),
          Nat.mul(4n, By.Main.cost(Def.run(sg, k, v), By.Know.nil{}, 1n))),
       Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, Who.Code.with(fd, Def.run(sg, k, v))}))),
          Nat.add(By.Main.cost(Def.run(sg, k, v), By.Know.nil{}, 1n), Nms.n5256()))):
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
  +he : Bwk.EnvMatch(fenv, kn) = Bwk.env.of.match([Fl.Atom.imm{Fl.Val.nil{}}], kn, ({==}, Unit{}))
  +hfb = code.both(cw, o, fenv, 0n, Nil{}, 1n, senv, ke, 1n, Cd.Out{0, 1n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hft = code.self_top(cw, o, fenv, 0n, Nil{}, 1n, senv, ke, 1n, Cd.Out{0, 1n, Nil{}}, kn, 2n, False{}, hsl, {==}, {==}, {==}, he, {==})
  +hblk = block.both(cw, o, Nt.Fn.call(k), Fl.Way.run{}, 0n, fenv, 0n, Nil{}, 1n, senv, ke, 1n, kn, 2n, x1, x2, x3, {==}, {==}, {==}, {==}, {==}, hfb, hft)
  +hres = flat.blocks.both(Fa.Code.flat(cw, o, fenv, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, mc, 0n, 0n, hblk, {==}, {==})
  +rbs = Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})
  +hw = K.p2.fst(Le(Blocks.w(rbs), Nat.add(Nat.mul(4n, mc), 0n)), Le(Nat.mul(Nms.n16(), Blocks.top0(rbs)), Nat.max(Nat.add(mc, Nms.n5256()), 0n)), hres)
  +ht = K.p2.snd(Le(Blocks.w(rbs), Nat.add(Nat.mul(4n, mc), 0n)), Le(Nat.mul(Nms.n16(), Blocks.top0(rbs)), Nat.max(Nat.add(mc, Nms.n5256()), 0n)), hres)
  %main.cost.with(fd, c0, By.Know.nil{}, 1n) :
    K.P2(Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), Nat.mul(4n, _)),
         Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), Nat.add(_, Nms.n5256())))
  (Li.lin([Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), mc],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.k{0n}}}],
     Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}, {==}, (hw, {==})),
   (%Mx.max.zero(Nat.add(mc, Nms.n5256())) :
     Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), _); ht))

def Least(+l: Nat, +v: Bk.Term) -> Nat:
  Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nms.n72(), l), Nat.add(3n, Pg.Form.size.term(v))), 3n))

def DefBoth(+c_bs: List<&2, Fl.Block>, +v_bs: List<&2, Fl.Block>, +t_bs: List<&2, Fl.Block>, +n: Nat) -> Data:
  K.P2(Le(Nat.add(Blocks.w(c_bs), Nat.add(Blocks.w(v_bs), Blocks.w(t_bs))), Nat.mul(Nms.n256(), n)),
       K.P2(Le(Nat.mul(Nms.n16(), Blocks.top0(c_bs)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256())),
            K.P2(Le(Nat.mul(Nms.n16(), Blocks.top0(v_bs)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256())),
                 Le(Nat.mul(Nms.n16(), Blocks.top0(t_bs)), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256())))))

def fun.some.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>,
  +few: Le(List.length(&2, Bool, qs), Nms.n18()), +some: Le(1n+List.length(&2, Bool, qs), Te.count(v))) ->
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
  +hf : Le(Nat.add(Nat.add(Nms.n1372(), Nat.mul(Nms.n279(), j)), f), Nat.mul(Nms.n64(), n)) =
    some.sum(Nms.n5000(), {==}, i, j, l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      fun.main(sg, k, v, True{}, Pc.Size.small{}), fun.main(sg, k, v, True{}, Pc.Size.mid{}), fun.main(sg, k, v, True{}, Pc.Size.large{}),
      some, few, {==})
  +hsides = sides.fun.both(ns, k, dead, cw, qs, few)
  Asw = Le(Nat.add(Blocks.w(Fa.Def.call(ns, Con{dead, qs}, d)), Blocks.w(Fa.Def.value(Con{dead, qs}, d))), Nat.mul(4n, Nat.add(Nms.n1060(), Nat.mul(Nms.n279(), j))))
  Act = Le(Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, d)), Nms.n328())
  Avt = Le(Blocks.top0(Fa.Def.value(Con{dead, qs}, d)), Nms.n328())
  +hsvw = K.p2.fst(Asw, K.P2(Act, Avt), hsides)
  +hcvt = K.p2.snd(Asw, K.P2(Act, Avt), hsides)
  +hct = K.p2.fst(Act, Avt, hcvt)
  +hvt = K.p2.snd(Act, Avt, hcvt)
  +htree = tree.side.both(fd, sg, nt, k, v, dead)
  Atw = Le(Blocks.w(Fa.Def.tree(nt, d)), Nat.add(Nat.mul(4n, f), Nms.n1248()))
  Att = Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.tree(nt, d))), Nat.add(f, Nms.n5256()))
  +htw = K.p2.fst(Atw, Att, htree)
  +htt = K.p2.snd(Atw, Att, htree)
  (Li.lin([Blocks.w(Fa.Def.call(ns, Con{dead, qs}, d)), Blocks.w(Fa.Def.value(Con{dead, qs}, d)), Blocks.w(Fa.Def.tree(nt, d)), j, f, n],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{Nms.n1060()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{3n}}}}},
      Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.k{Nms.n1248()}}},
      Li.Hy{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{5n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n256(), Li.Ex.v{5n}}, {==}, (hsvw, (htw, (hf, {==})))),
   (Li.lin([Blocks.top0(Fa.Def.call(ns, Con{dead, qs}, d)), n], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}}],
      Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hct, {==})),
    (Li.lin([Blocks.top0(Fa.Def.value(Con{dead, qs}, d)), n], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}}],
       Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hvt, {==})),
     Li.lin([Blocks.top0(Fa.Def.tree(nt, d)), f, j, n],
       [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}},
        Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.mul{Nms.n279(), Li.Ex.v{2n}}}, Li.Ex.v{1n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{3n}}}],
       Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{3n}}, Li.Ex.k{Nms.n5256()}}, {==}, (htt, (hf, {==}))))))

def fun.none.both.alg(+cw: Nat, +vw: Nat, +tw: Nat, +ct: Nat, +vt: Nat, +tt: Nat, +f: Nat, +n: Nat,
  hsvw: Le(Nat.add(cw, vw), Nat.mul(4n, Nat.add(Nms.n1060(), Nat.mul(Nms.n279(), List.length(&2, Bool, Nil{}))))),
  htw: Le(tw, Nat.add(Nat.mul(4n, f), Nms.n1248())),
  +hf: Le(Nat.add(Nms.n1372(), f), Nat.mul(Nms.n64(), n)),
  hct: Le(ct, Nms.n328()),
  hvt: Le(vt, Nms.n328()),
  htt: Le(Nat.mul(Nms.n16(), tt), Nat.add(f, Nms.n5256()))) ->
  K.P2(Le(Nat.add(cw, Nat.add(vw, tw)), Nat.mul(Nms.n256(), n)),
       K.P2(Le(Nat.mul(Nms.n16(), ct), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256())),
            K.P2(Le(Nat.mul(Nms.n16(), vt), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256())),
                 Le(Nat.mul(Nms.n16(), tt), Nat.add(Nat.mul(Nms.n64(), n), Nms.n5256()))))):
  (Li.lin([cw, vw, tw, f, n],
     [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nms.n4240()}},
      Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.k{Nms.n1248()}}},
      Li.Hy{4n, Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.v{3n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{4n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n256(), Li.Ex.v{4n}}, {==}, (hsvw, (htw, (hf, {==})))),
   (Li.lin([ct, n], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}}],
      Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hct, {==})),
    (Li.lin([vt, n], [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}}],
       Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hvt, {==})),
     Li.lin([tt, f, n],
       [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}},
        Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n1372()}, Li.Ex.v{1n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}}],
       Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n5256()}}, {==}, (htt, (hf, {==}))))))

# the same over any blocks, so that a checker need not write out those of a def
def fun.none.blocks(+c_bs: List<&2, Fl.Block>, +v_bs: List<&2, Fl.Block>, +t_bs: List<&2, Fl.Block>, +f: Nat, +n: Nat,
  hsides: K.P2(Le(Nat.add(Blocks.w(c_bs), Blocks.w(v_bs)), Nat.mul(4n, Nat.add(Nms.n1060(), Nat.mul(Nms.n279(), List.length(&2, Bool, Nil{}))))),
    K.P2(Le(Blocks.top0(c_bs), Nms.n328()), Le(Blocks.top0(v_bs), Nms.n328()))),
  +hf: Le(Nat.add(Nms.n1372(), f), Nat.mul(Nms.n64(), n)),
  htree: K.P2(Le(Blocks.w(t_bs), Nat.add(Nat.mul(4n, f), Nms.n1248())), Le(Nat.mul(Nms.n16(), Blocks.top0(t_bs)), Nat.add(f, Nms.n5256())))) -> DefBoth(c_bs, v_bs, t_bs, n):
  (hsvw, (hct, hvt)) = hsides
  (htw, htt) = htree
  fun.none.both.alg(Blocks.w(c_bs), Blocks.w(v_bs), Blocks.w(t_bs), Blocks.top0(c_bs), Blocks.top0(v_bs), Blocks.top0(t_bs), f, n, hsvw, htw, hf, hct, hvt, htt)

def fun.none.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  DefBoth(Fa.Def.call(ns, [dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value([dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  +l = List.length(&2, Word(8n), k)
  +n = Least(l, v)
  +x1 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.small{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x2 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.mid{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +x3 = Pc.Cost(Main(sg, k, v, Args()), Pc.Size.large{}, [By.Know.nil{}, Two(), Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf : Le(Nat.add(Nms.n1372(), f), Nat.mul(Nms.n64(), n)) =
    none.sum(Nms.n5000(), {==}, 0n, l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      fun.main(sg, k, v, False{}, Pc.Size.small{}), fun.main(sg, k, v, False{}, Pc.Size.mid{}), fun.main(sg, k, v, False{}, Pc.Size.large{}),
      {==}, {==})
  fun.none.blocks(Fa.Def.call(ns, [dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}), Fa.Def.value([dead], Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
    Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}), f, n,
    sides.fun.both(ns, k, dead, Who.Code.with(fd, Def.fun(sg, k, v)), Nil{}, {==}), hf, tree.side.both(fd, sg, nt, k, v, dead))

# flags with two names: a checker compares the names, not the blocks
def fun.flags.both(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +rs: List<&2, Bool>, e: {qs == rs : List<&2, Bool>},
  h: DefBoth(Fa.Def.call(ns, Con{dead, qs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, qs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v))) ->
  DefBoth(Fa.Def.call(ns, Con{dead, rs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, rs}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  %e : DefBoth(Fa.Def.call(ns, Con{dead, _}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, _}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v))
  h

def fun.of.both(r: Maybe<&2, List<&2, Bool>>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool,
  e: {Fc.Term.flags(v) == r : Maybe<&2, List<&2, Bool>>}) ->
  DefBoth(Fa.Def.call(ns, Con{dead, Rest(r)}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.value(Con{dead, Rest(r)}, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Fa.Def.tree(nt, Cd0.Def.fun{k, dead, Who.Code.with(fd, Def.fun(sg, k, v))}),
          Least(List.length(&2, Word(8n), k), v)):
  match r e:
    case Some{Con{+x, +ds}} e0:
      +qs = Fc.Flags.take(Nms.n18(), ds)
      +h = take.few(Nms.n18(), ds)
      +h1 = K.p2.fst(Le(List.length(&2, Bool, qs), Nms.n18()), Le(List.length(&2, Bool, qs), List.length(&2, Bool, ds)), h)
      +h2 = K.p2.snd(Le(List.length(&2, Bool, qs), Nms.n18()), Le(List.length(&2, Bool, qs), List.length(&2, Bool, ds)), h)
      fun.flags.both(fd, sg, ns, nt, k, v, dead, qs, Rest(Some{Con{x, ds}}), {==}, fun.some.both(fd, sg, ns, nt, k, v, dead, qs, h1,
        (%Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e0) : Le(1n+List.length(&2, Bool, qs), Te.Flags.count(_)); h2)))
    case Some{Nil{}} _:
      fun.flags.both(fd, sg, ns, nt, k, v, dead, Nil{}, Rest(Some{Nil{}}), {==}, fun.none.both(fd, sg, ns, nt, k, v, dead))
    case None{} _:
      fun.flags.both(fd, sg, ns, nt, k, v, dead, Nil{}, Rest(None{}), {==}, fun.none.both(fd, sg, ns, nt, k, v, dead))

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
  +hf : Le(Nat.add(0n, f), Nat.mul(Nms.n64(), n)) =
    run.sum(Nms.n5000(), l, 3n, Pg.Form.size.term(v), x1, x2, x3,
      run.main(sg, k, v, Pc.Size.small{}), run.main(sg, k, v, Pc.Size.mid{}), run.main(sg, k, v, Pc.Size.large{}))
  +hrside = run.side.both(fd, sg, ns, k, v)
  Arw = Le(Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), Nat.mul(4n, f))
  Art = Le(Nat.mul(Nms.n16(), Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw}))), Nat.add(f, Nms.n5256()))
  +hcw = K.p2.fst(Arw, Art, hrside)
  +hct = K.p2.snd(Arw, Art, hrside)
  %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, Def.run(sg, k, v)}), Cd0.Def.run{k, cw}, def.with.run(fd, k, Def.run(sg, k, v))) :
    DefBoth(Fa.Def.call(ns, Nil{}, _), Fa.Def.value(Nil{}, _), Fa.Def.tree(nt, _), n)
  (Li.lin([Blocks.w(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), f, n],
     [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{4n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}}],
     Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.mul{Nms.n256(), Li.Ex.v{2n}}, {==}, (hcw, (hf, {==}))),
   (Li.lin([Blocks.top0(Fa.Def.call(ns, Nil{}, Cd0.Def.run{k, cw})), f, n],
      [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nms.n5256()}}},
       Li.Hy{1n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}, Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}}],
      Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hct, (hf, {==}))),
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
  {St.Bodies.len(Con{b, rest}) == Nat.add(Rln.Body.len(b), St.Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def body.top.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +acc: Nat) ->
  {Lk.Bodies.top(Con{b, rest}, acc) == Lk.Bodies.top(rest, Nat.max(Rto.Body.top(b), acc)) : Nat}:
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
        Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b))), St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{}))),
        Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b))), Blocks.w(rest)),
        body.len.con(Cd.Fun.body(Sl.Block.fun(b)), Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})),
        Equal.cong(Nat, Nat, z => Nat.add(Rln.Body.len(Cd.Fun.body(Sl.Block.fun(b))), z),
          St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(rest), Nil{})), Blocks.w(rest), blocks.each.len(rest)))

def blocks.each.top(bs: List<&2, Fl.Block>, +acc: Nat) ->
  {Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), acc) == Nat.max(Blocks.top0(bs), acc) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Rto.Body.top(Cd.Fun.body(Sl.Block.fun(b)))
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
      Land.Known.infos(~Tune.limits(), None{}, Part.Names.at(k, v), all)
    case _:
      Land.Known.infos(~Tune.limits(), Part.Own.at(~Tune.limits(), all, k, v), Part.Names.at(k, v), all)

def Def.blocks.plain(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> List<&2, Fl.Block>:
  match d:
    case Bk.Def{+k, _, +v, _}:
      Who.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v))

def def.blocks.eq.go(s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  ec: {Cf.code(all, k, v) == Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), Cf.core(k, v))) : Cd0.Def},
  ea: {Dr.Info.ds(Part.Info.at(~Tune.limits(), all, k, v)) == Pl.Def.args(Cf.core(k, v)) : List<&2, Bool>}) ->
  {Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, all), s, Cf.core(k, v)) ==
   Who.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v)) : List<&2, Fl.Block>}:
  match s:
    case Nt.Side.call{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(Part.Info.at(~Tune.limits(), all, k, v)), Pl.Def.args(d), ea) :
        {Fa.Def.call(Land.Known.infos(~Tune.limits(), Part.Own.at(~Tune.limits(), all, k, v), Part.Names.at(k, v), all), _, Cf.code(all, k, v)) == Fa.Def.call(Land.Known.infos(~Tune.limits(), Part.Own.at(~Tune.limits(), all, k, v), Part.Names.at(k, v), all), Pl.Def.args(d), cw) : List<&2, Fl.Block>}
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.call(Land.Known.infos(~Tune.limits(), Part.Own.at(~Tune.limits(), all, k, v), Part.Names.at(k, v), all), Pl.Def.args(d), z), Cf.code(all, k, v), cw, ec)
    case Nt.Side.value{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(Part.Info.at(~Tune.limits(), all, k, v)), Pl.Def.args(d), ea) :
        {Fa.Def.value(_, Cf.code(all, k, v)) == Fa.Def.value(Pl.Def.args(d), cw) : List<&2, Fl.Block>}
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.value(Pl.Def.args(d), z), Cf.code(all, k, v), cw, ec)
    case Nt.Side.tree{}:
      +d = Cf.core(k, v)
      +cw = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d))
      Equal.cong(Cd0.Def, List<&2, Fl.Block>, z => Fa.Def.tree(Land.Known.infos(~Tune.limits(), None{}, Part.Names.at(k, v), all), z), Cf.code(all, k, v), cw, ec)

def def.blocks.eq(+s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Part.Body.at(all, k, v)) ->
  {Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, all), s, Cf.core(k, v)) == Def.blocks.plain(all, s, Cf.core(k, v)) : List<&2, Fl.Block>}:
  +fd = Bw.Book.found(all)
  +sg = Nv.Sigs.of(all)
  +d = Cf.core(k, v)
  def.blocks.eq.go(s, all, k, v, Part.code.with(fd, sg, d), Part.args.same(~Tune.limits(), all, k, v, g))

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

def size.name.eq(+k: List<&2, Word(8n)>) -> {Pg.Form.size.name(k) == Nat.add(Nat.mul(Nms.n72(), List.length(&2, Word(8n), k)), 3n) : Nat}:
  K.add.comm(3n, Nat.mul(Nms.n72(), List.length(&2, Word(8n), k)))

def defs.w.le(+all: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) ->
  Le(Defs.w(all, ds), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T1, +v, +o}, +rest}:
      +d0 = Cf.core(k, v)
      +db = total.both(Nv.Term.is_fun(v), Nv.Term.arity(v), Bw.Book.found(all), Nv.Sigs.of(all), Tab(Nt.Side.call{}, all, k, v), Tab(Nt.Side.tree{}, all, k, v), k, v)
      +n0 = Least(List.length(&2, Word(8n), k), v)
      +hw = K.p2.fst(Le(Three.w(all, d0), Nat.mul(Nms.n256(), n0)),
        K.P2(Le(Nat.mul(Nms.n16(), Blocks.top0(Def.blocks.plain(all, Nt.Side.call{}, d0))), Nat.add(Nat.mul(Nms.n64(), n0), Nms.n5256())),
          K.P2(Le(Nat.mul(Nms.n16(), Blocks.top0(Def.blocks.plain(all, Nt.Side.value{}, d0))), Nat.add(Nat.mul(Nms.n64(), n0), Nms.n5256())),
               Le(Nat.mul(Nms.n16(), Blocks.top0(Def.blocks.plain(all, Nt.Side.tree{}, d0))), Nat.add(Nat.mul(Nms.n64(), n0), Nms.n5256())))), db)
      +hr = defs.w.le(all, rest)
      +hT = size.three.term(T1)
      +en = size.name.eq(k)
      %Equal.sym(Nat, Pg.Form.size.name(k), Nat.add(Nat.mul(Nms.n72(), List.length(&2, Word(8n), k)), 3n), en) : Le(Nat.add(Three.w(all, d0), Defs.w(all, rest)), Nat.mul(Nms.n256(), Nat.add(15n, Nat.add(Nat.add(_, Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v))), Pg.Form.size.defs(rest)))))
      Li.lin([Three.w(all, d0), Defs.w(all, rest), List.length(&2, Word(8n), k), Pg.Form.size.term(T1), Pg.Form.size.term(v), Pg.Form.size.defs(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nms.n256(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}}, Li.Ex.k{3n}}}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{Nms.n256(), Li.Ex.v{5n}}},
         Li.Hy{Nms.n256(), Li.Ex.k{3n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}},
        Li.Ex.mul{Nms.n256(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}}},
        {==}, (hw, (hr, (hT, {==}))))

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
      Li.lin([Side.w(all, Nt.Side.call{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bv0, Side.w(all, Nt.Side.value{}, d0), 0n), Bool.pick(Nat, bt0, Side.w(all, Nt.Side.tree{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
    case Nt.Side.call{} False{} _ _ hcf _ _:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.call{}, k0}), hcf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.call{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, False{}, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), True{}, Same.home.refl(Nt.Home.def{Nt.Side.call{}, k0})), hself))
    case Nt.Side.value{} +bc0 True{} +bt0 _ _ _:
      +h = ih(bc0, False{}, bt0,
        (Plb.has.ok.tail(bc0, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
         (hn,
          Plb.has.ok.tail(bt0, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      Li.lin([Side.w(all, Nt.Side.value{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bc0, Side.w(all, Nt.Side.call{}, d0), 0n), Bool.pick(Nat, bt0, Side.w(all, Nt.Side.tree{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
    case Nt.Side.value{} _ False{} _ _ hvf _:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.value{}, k0}), hvf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.value{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, bc, False{}, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), True{}, Same.home.refl(Nt.Home.def{Nt.Side.value{}, k0})), hself))
    case Nt.Side.tree{} +bc0 +bv0 True{} _ _ _:
      +h = ih(bc0, bv0, False{},
        (Plb.has.ok.tail(bc0, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
         (Plb.has.ok.tail(bv0, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv),
          hn)))
      Li.lin([Side.w(all, Nt.Side.tree{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)),
              Bool.pick(Nat, bc0, Side.w(all, Nt.Side.call{}, d0), 0n), Bool.pick(Nat, bv0, Side.w(all, Nt.Side.value{}, d0), 0n),
              Homes.w(all, Plb.Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
    case Nt.Side.tree{} _ _ False{} _ _ htf:
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.tree{}, k0}), htf)
      K.ft(Le(Nat.add(Side.w(all, Nt.Side.tree{}, d0), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
              Nat.add(AvailW(all, bc, bv, False{}, d0), Homes.w(all, Plb.Rem(rest, k0), t))),
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), True{}, Same.home.refl(Nt.Home.def{Nt.Side.tree{}, k0})), hself))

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
      Li.lin([Maybe.w(all, s, Nm.Trie.get(Bk.Def, k, t)), Homes.w(all, rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), AvailW(all, bc, bv, bt, d0), Homes.w(all, Plb.Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, {==}, (h, {==}))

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
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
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
      Li.lin([Homes.w(all, hs, Nm.Trie.set(Bk.Def, k0, Some{c0}, Bd.Defs.of(rest))), Three.w(all, c0), Homes.w(all, Plb.Rem(hs, k0), Bd.Defs.of(rest)), Defs.w(all, rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h1, (h2, {==})))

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
        Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
        Nat.add(St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), St.Bodies.len(r)),
        body.len.con(b, Ls.Funs.bodies(rest, r)),
        Equal.trans(Nat,
          Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
          Nat.add(Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)),
          Nat.add(St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), St.Bodies.len(r)),
          Equal.trans(Nat,
            Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, r))),
            Nat.add(Rln.Body.len(b), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r))),
            Nat.add(Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)),
            Equal.cong(Nat, Nat, z => Nat.add(Rln.Body.len(b), z), St.Bodies.len(Ls.Funs.bodies(rest, r)), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r)), funs.bodies.len(rest, r)),
            Equal.sym(Nat, Nat.add(Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(r)), Nat.add(Rln.Body.len(b), Nat.add(St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r))),
              K.add.assoc(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{})), St.Bodies.len(r)))),
          Equal.cong(Nat, Nat, z => Nat.add(z, St.Bodies.len(r)),
            Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}),
            Equal.sym(Nat, St.Bodies.len(Con{b, Ls.Funs.bodies(rest, Nil{})}), Nat.add(Rln.Body.len(b), St.Bodies.len(Ls.Funs.bodies(rest, Nil{}))), body.len.con(b, Ls.Funs.bodies(rest, Nil{}))))))

def funs.bodies.top.step(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +acc: Nat) ->
  {Lk.Bodies.top(Ls.Funs.bodies(fs, r), acc) == Lk.Bodies.top(r, Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), acc)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +b = Cd.Fun.body(f)
      Equal.trans(Nat,
        Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, r)}, acc),
        Lk.Bodies.top(Ls.Funs.bodies(rest, r), Nat.max(Rto.Body.top(b), acc)),
        Lk.Bodies.top(r, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc)),
        body.top.con(b, Ls.Funs.bodies(rest, r), acc),
        Equal.trans(Nat,
          Lk.Bodies.top(Ls.Funs.bodies(rest, r), Nat.max(Rto.Body.top(b), acc)),
          Lk.Bodies.top(r, Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Rto.Body.top(b), acc))),
          Lk.Bodies.top(r, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc)),
          funs.bodies.top.step(rest, r, Nat.max(Rto.Body.top(b), acc)),
          Equal.cong(Nat, Nat, z => Lk.Bodies.top(r, z),
            Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Rto.Body.top(b), acc)),
            Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc),
            Equal.sym(Nat, Lk.Bodies.top(Con{b, Ls.Funs.bodies(rest, Nil{})}, acc), Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Rto.Body.top(b), acc)), body.top.con(b, Ls.Funs.bodies(rest, Nil{}), acc)))))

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
      %Equal.sym(Nat, Pg.Form.size.name(n), Nat.add(Nat.mul(Nms.n72(), List.length(&2, Word(8n), n)), 3n), en) : Le(Least(List.length(&2, Word(8n), n), v0), Nat.add(15n, Nat.add(Nat.add(_, Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v0))), Pg.Form.size.defs(rest))))
      Li.lin([List.length(&2, Word(8n), n), Pg.Form.size.term(T1), Pg.Form.size.term(v0), Pg.Form.size.defs(rest)],
        [Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{1n}}],
        Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}},
        Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}},
        {==}, (hT, {==}))
    case False{} _ e2:
      +hr = ih(e2)
      Li.lin([Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(rest), Pg.Form.size.name(n), Pg.Form.size.term(T1), Pg.Form.size.term(v0)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{1n}}}, {==}, (hr, {==}))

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
  Le(Nat.mul(Nms.n16(), Blocks.top0(Def.blocks.plain(all, s, Cf.core(k, v)))), Nat.add(Nat.mul(Nms.n64(), Least(List.length(&2, Word(8n), k), v)), Nms.n5256())):
  match s db:
    case Nt.Side.call{} Tuple{_, Tuple{hc, _}}:
      hc
    case Nt.Side.value{} Tuple{_, Tuple{_, Tuple{hv, _}}}:
      hv
    case Nt.Side.tree{} Tuple{_, Tuple{_, Tuple{_, ht}}}:
      ht

def def.side.top.le(+s: Nt.Side, +all: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(Nat.mul(Nms.n16(), Blocks.top0(Def.blocks.plain(all, s, Cf.core(k, v)))), Nat.add(Nat.mul(Nms.n64(), Least(List.length(&2, Word(8n), k), v)), Nms.n5256())):
  def.side.top.le.go(s, all, k, v,
    total.both(Nv.Term.is_fun(v), Nv.Term.arity(v), Bw.Book.found(all), Nv.Sigs.of(all), Tab(Nt.Side.call{}, all, k, v), Tab(Nt.Side.tree{}, all, k, v), k, v))

def part.step.both(m: Maybe<Bk.Term>, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +acc: Nat,
  em: {Gh.bod(El.Book.get(all, k)) == m : Maybe<Bk.Term>},
  +eg: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  hacc: Le(Nat.mul(Nms.n16(), acc), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())),
  ih: @+acc2: Nat -> Le(Nat.mul(Nms.n16(), acc2), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())) ->
    K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
         Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), acc2)),
            Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())))) ->
  K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)) ==
        Nat.add(Homes.w(all, Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
       Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), acc)),
          Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256()))):
  match m em eg:
    case None{} _ eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)) ==
              Nat.add(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)) : Nat},
             Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), acc)),
                Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())))
      ih(acc, hacc)
    case Some{+v} em0 eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, all), s, d0)
      +eb : {bs_def == bs : List<&2, Fl.Block>} = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(~Tune.limits(), bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(~Tune.limits(), z), bs_def, bs, eb),
          Pe.side(~Tune.limits(), s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +rest_bs = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)
      +acc2 = Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), acc)
      +etop_acc : {acc2 == Nat.max(Blocks.top0(bs), acc) : Nat} =
        Equal.trans(Nat, acc2, Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), acc), Nat.max(Blocks.top0(bs), acc),
          Equal.cong(List<&2, Nt.Fun>, Nat, z => Lk.Bodies.top(Ls.Funs.bodies(z, Nil{}), acc), fs, Sl.Blocks.each(bs), ef),
          blocks.each.top(bs, acc))
      +hsize = book.get.size(all, k, v, em0)
      +ht_bs = def.side.top.le(s, all, k, v)
      +hacc2 : Le(Nat.mul(Nms.n16(), acc2), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())) =
        (%Equal.sym(Nat, acc2, Nat.max(Blocks.top0(bs), acc), etop_acc) : Le(Nat.mul(Nms.n16(), _), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256()));
         mul16.max.le(Blocks.top0(bs), acc, Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256()),
           Li.lin([Blocks.top0(bs), Least(List.length(&2, Word(8n), k), v), Pg.Form.size.defs(all)],
             [Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}},
              Li.Hy{Nms.n64(), Li.Ex.v{1n}, Li.Ex.v{2n}}],
             Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{2n}}, Li.Ex.k{Nms.n5256()}}, {==}, (ht_bs, (hsize, {==}))),
           hacc))
      +hrest = ih(acc2, hacc2)
      +el_rest = K.p2.fst({St.Bodies.len(rest_bs) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
        Le(Nat.mul(Nms.n16(), Lk.Bodies.top(rest_bs, acc2)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())), hrest)
      +ht_rest = K.p2.snd({St.Bodies.len(rest_bs) == Nat.add(Homes.w(all, rest, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
        Le(Nat.mul(Nms.n16(), Lk.Bodies.top(rest_bs, acc2)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())), hrest)
      +el_fs : {St.Bodies.len(Ls.Funs.bodies(fs, Nil{})) == Side.w(all, s, d0) : Nat} =
        Equal.trans(Nat, St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), St.Bodies.len(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{})), Side.w(all, s, d0),
          Equal.cong(List<&2, Nt.Fun>, Nat, z => St.Bodies.len(Ls.Funs.bodies(z, Nil{})), fs, Sl.Blocks.each(bs), ef),
          blocks.each.len(bs))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)) ==
              Nat.add(Nat.add(Maybe.w(all, s, _), Homes.w(all, rest, Bd.Defs.of(all))), St.Bodies.len(base)) : Nat},
             Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), acc)),
                Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())))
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
         Le(Nat.mul(Nms.n16(), _), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())); ht_rest))

def parts.both(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +acc: Nat,
  hacc: Le(Nat.mul(Nms.n16(), acc), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())),
  hbase: @+a0: Nat -> Le(Nat.mul(Nms.n16(), a0), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256())) ->
    Le(Nat.mul(Nms.n16(), Lk.Bodies.top(base, a0)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256()))) ->
  K.P2({St.Bodies.len(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)) ==
        Nat.add(Homes.w(all, hs, Bd.Defs.of(all)), St.Bodies.len(base)) : Nat},
       Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), acc)),
          Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(all)), Nms.n5256()))):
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

def funs.both.by_rt(+fs: List<&2, Nt.Fun>,
  hw: Le(Rln.Funs.w(fs), Nms.n500()),
  ht: Le(Rto.Funs.top(fs, 0n), Nms.n16())) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(fs, Nil{})), Nms.n500()),
       Le(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), 0n), Nms.n16())):
  +bs = Ls.Funs.bodies(fs, Nil{})
  ((%Equal.sym(Nat, St.Bodies.len(bs), Rln.Bodies.len(bs), St.bodies.len.rln(bs)) : Le(_, Nms.n500());
    K.le.trans(Rln.Bodies.len(bs), Rln.Funs.w(fs), Nms.n500(), Rln.funs.w.le(fs), hw)),
   K.le.trans(Lk.Bodies.top(bs, 0n), Rto.Funs.top(fs, 0n), Nms.n16(), Rto.funs.top.le(fs, 0n, 0n, {==}), ht))

def start.both.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{})), Nms.n500()),
       Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{}), 0n), Nms.n16())):
  match g:
    case Some{Nv.Sig.fun{+ar}}:
      funs.both.by_rt(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), Some{Nv.Sig.fun{ar}}))}})), {==}, {==})
    case Some{Nv.Sig.run{}}:
      funs.both.by_rt(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), Some{Nv.Sig.run{}}))}})), {==}, {==})
    case None{}:
      funs.both.by_rt(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), None{}))}})), {==}, {==})

def start.both(+ds: List<&2, Bk.Def>) ->
  K.P2(Le(St.Bodies.len(Ls.Funs.bodies(Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Nil{})), Nms.n500()),
       Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Nil{}), 0n), Nms.n16())):
  start.both.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)),
    Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), [Pg.Program.name.main()], Bd.Known.ifaces(Bd.Known.of(~Tune.limits(), 0n, ds)))))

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
         %Equal.sym(Nat, Nat.max(n, 0n), n, Mx.max.zero(n)) : {Nat.max(x, Nat.max(n, a)) == Nat.max(Nat.max(x, _), a) : Nat};
         Equal.sym(Nat, Nat.max(Nat.max(x, n), a), Nat.max(x, Nat.max(n, a)), max.assoc(x, n, a))))

def rt.len.le.of(+bs: List<&2, Cd.Body>, h: Le(Rln.Bodies.len(bs), Nms.n50000())) -> Le(St.Bodies.len(bs), Nms.n50000()):
  %Equal.sym(Nat, St.Bodies.len(bs), Rln.Bodies.len(bs), St.bodies.len.rln(bs)) : Le(_, Nms.n50000())
  h

def rt.len.le(+y: Rt.Layout) -> Le(St.Bodies.len(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), Nms.n50000()):
  rt.len.le.of(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), Rln.rt.len.le(y))

def rt.top.le(+y: Rt.Layout) -> Le(Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 0n), Nms.n328()):
  Rto.rt.top.le(y)

def boot.len.le(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  Le(Rln.Body.len(Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)), Nms.n500()):
  St.boot.len.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def turn.len.le() -> Le(Rln.Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), Nms.n500()):
  St.turn.len.le()

def base.top.le(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +a0: Nat,
  hrst: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Nms.n328()),
  ha0: Le(Nat.mul(Nms.n16(), a0), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()))) ->
  Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Nil{})), a0)),
     Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())):
  +sf = Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds)))
  +a1 = Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), a0)
  +hs = start.both(ds)
  +hst = K.p2.snd(Le(St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), Nms.n500()), Le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), Nms.n16()), hs)
  +ha1 : Le(Nat.mul(Nms.n16(), a1), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())) =
    (%Equal.sym(Nat, a1, Nat.max(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), a0), bodies.top.acc.max(Ls.Funs.bodies(rs, Nil{}), a0)) :
      Le(Nat.mul(Nms.n16(), _), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()));
     mul16.max.le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), a0, Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()),
       Li.lin([Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Pg.Form.size.defs(ds)],
         [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n328()}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hrst, {==})),
       ha0))
  %Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), a0), Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), a1), funs.bodies.top.step(rs, Ls.Funs.bodies(sf, Nil{}), a0)) :
    Le(Nat.mul(Nms.n16(), _), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()))
  %Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), a1), Nat.max(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), a1), bodies.top.acc.max(Ls.Funs.bodies(sf, Nil{}), a1)) :
    Le(Nat.mul(Nms.n16(), _), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()))
  mul16.max.le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), a1, Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()),
    Li.lin([Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), Pg.Form.size.defs(ds)],
      [Li.Hy{Nms.n16(), Li.Ex.v{0n}, Li.Ex.k{Nms.n16()}}], Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{1n}}, Li.Ex.k{Nms.n5256()}}, {==}, (hst, {==})),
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

def le.const.base() -> Le(Nat.add(Nms.n1005(), Nms.n50500()), Nms.n60000()):
  {==}

def source.len.combine.alg(+x0: Nat, +x1: Nat, +x2: Nat, +hw: Nat, +bbase: Nat, +m: Nat, +c1: Nat, +c2: Nat,
  h0: Le(x0, Nms.n500()), h1: Le(x1, Nms.n500()), h2: Le(x2, Nat.add(hw, bbase)),
  hm: Le(hw, m), hb: Le(bbase, c1), hc: Le(Nat.add(Nms.n1005(), c1), c2)) ->
  Le(Nat.add(Nat.add(x0, Nat.add(x1, x2)), 5n), Nat.add(c2, m)):
  Li.lin([x0, x1, x2, hw, bbase, m, c1, c2],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n500()}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{Nms.n500()}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{5n}},
     Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{6n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n1005()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{5n}},
    Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{5n}}, {==},
    (h0, (h1, (h2, (hm, (hb, (hc, {==})))))))

def source.len.combine(+b_boot: Cd.Body, +b_turn: Cd.Body, +pb: List<&2, Cd.Body>, +hw: Nat, +bbase: Nat, +sz: Nat,
  hboot: Le(Rln.Body.len(b_boot), Nms.n500()), hturn: Le(Rln.Body.len(b_turn), Nms.n500()),
  el_pb: {St.Bodies.len(pb) == Nat.add(hw, bbase) : Nat},
  hw_le: Le(hw, Nat.mul(Nms.n256(), sz)), hb_le: Le(bbase, Nms.n50500())) ->
  Le(Nat.add(St.Bodies.len(Con{b_boot, Con{b_turn, pb}}), 5n), Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), sz))):
  +e_all : {St.Bodies.len(Con{b_boot, Con{b_turn, pb}}) == Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), St.Bodies.len(pb))) : Nat} =
    Equal.trans(Nat, St.Bodies.len(Con{b_boot, Con{b_turn, pb}}),
      Nat.add(Rln.Body.len(b_boot), St.Bodies.len(Con{b_turn, pb})),
      Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), St.Bodies.len(pb))),
      body.len.con(b_boot, Con{b_turn, pb}),
      Equal.cong(Nat, Nat, z => Nat.add(Rln.Body.len(b_boot), z), St.Bodies.len(Con{b_turn, pb}), Nat.add(Rln.Body.len(b_turn), St.Bodies.len(pb)), body.len.con(b_turn, pb)))
  %Equal.sym(Nat, St.Bodies.len(Con{b_boot, Con{b_turn, pb}}), Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), St.Bodies.len(pb))), e_all) :
    Le(Nat.add(_, 5n), Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), sz)))
  source.len.combine.alg(Rln.Body.len(b_boot), Rln.Body.len(b_turn), St.Bodies.len(pb), hw, bbase, Nat.mul(Nms.n256(), sz), Nms.n50500(), Nms.n60000(),
    hboot, hturn, Li.eq.le(St.Bodies.len(pb), Nat.add(hw, bbase), el_pb), hw_le, hb_le, le.const.base())

def source.len.top.of(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  hboot: Le(Rln.Body.len(b_boot), Nms.n500()), hturn: Le(Rln.Body.len(b_turn), Nms.n500()),
  hrsw: Le(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), Nms.n50000()),
  hrst: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Nms.n328())) ->
  K.P2(Le(Nat.add(St.Bodies.len(Con{b_boot, Con{b_turn,
            Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})}}), 5n),
          Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds)))),
       Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}), 8n)),
          Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()))):
  +sf = Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds)))
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))
  +pb = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))), base)
  +hp = parts.both(ds, hs, base, 8n,
    Li.lin([Pg.Form.size.defs(ds)], Nil{}, Li.Ex.k{Nms.n128()}, Li.Ex.add{Li.Ex.mul{Nms.n64(), Li.Ex.v{0n}}, Li.Ex.k{Nms.n5256()}}, {==}, {==}),
    +a0 => ha0 => base.top.le(rs, ds, a0, hrst, ha0))
  +el_pb = K.p2.fst({St.Bodies.len(pb) == Nat.add(Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base)) : Nat},
    Le(Nat.mul(Nms.n16(), Lk.Bodies.top(pb, 8n)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())), hp)
  +ht_pb = K.p2.snd({St.Bodies.len(pb) == Nat.add(Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base)) : Nat},
    Le(Nat.mul(Nms.n16(), Lk.Bodies.top(pb, 8n)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())), hp)
  +hstart = start.both(ds)
  +hsw = K.p2.fst(Le(St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), Nms.n500()), Le(Lk.Bodies.top(Ls.Funs.bodies(sf, Nil{}), 0n), Nms.n16()), hstart)
  +el_base : {St.Bodies.len(base) == Nat.add(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{}))) : Nat} =
    funs.bodies.len(rs, Ls.Funs.bodies(sf, Nil{}))
  +hb_le : Le(St.Bodies.len(base), Nms.n50500()) =
    (%Equal.sym(Nat, St.Bodies.len(base), Nat.add(St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{}))), el_base) : Le(_, Nms.n50500());
     +h50k : Le(Nat.add(Nms.n50000(), Nms.n500()), Nms.n50500()) =
       (%Equal.sym(Nat, U32.to_nat(50500), Nat.add(Nms.n50000(), Nms.n500()), {==}) : Le(_, Nms.n50500());
        %Equal.sym(Nat, U32.to_nat(50500), Nms.n50500(), {==}) : Le(U32.to_nat(50500), _);
        Q.le.nat(50500, 50500, {==}))
     Li.lin([St.Bodies.len(Ls.Funs.bodies(rs, Nil{})), St.Bodies.len(Ls.Funs.bodies(sf, Nil{})), Nms.n50000(), Nms.n50500()],
       [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{Nms.n500()}},
        Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nms.n500()}}, Li.Ex.v{3n}}],
       Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (hrsw, (hsw, (h50k, {==})))))
  +hw_le : Le(Homes.w(ds, hs, Bd.Defs.of(ds)), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds))) =
    K.le.trans(Homes.w(ds, hs, Bd.Defs.of(ds)), Defs.w(ds, ds), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds)),
      homes.w.le(ds, ds, hs, once), defs.w.le(ds, ds))
  (source.len.combine(b_boot, b_turn, pb, Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base), Pg.Form.size.defs(ds),
     hboot, hturn, el_pb, hw_le, hb_le),
   ht_pb)

def source.len.top(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  K.P2(Le(Nat.add(St.Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
            Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
              Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})}}), 5n),
          Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds)))),
       Le(Nat.mul(Nms.n16(), Lk.Bodies.top(Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}), 8n)),
          Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256()))):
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

def cancel16.le.if(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_le(a, b) == c : Bool}, h: Le(Nat.mul(Nms.n16(), a), Nat.mul(Nms.n16(), b))) -> Le(a, b):
  match c ec:
    case True{} e:
      e
    case False{} e:
      K.ff(Le(a, b),
        Li.lin([a, b],
          [Li.Hy{Nms.n16(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}},
           Li.Hy{1n, Li.Ex.mul{Nms.n16(), Li.Ex.v{0n}}, Li.Ex.mul{Nms.n16(), Li.Ex.v{1n}}}],
          Li.Ex.k{Nms.n16()}, Li.Ex.k{0n}, {==}, (le.false.gt(a, b, e), (h, {==}))))

def cancel16.le(+a: Nat, +b: Nat, h: Le(Nat.mul(Nms.n16(), a), Nat.mul(Nms.n16(), b))) -> Le(a, b):
  cancel16.le.if(Nat.is_le(a, b), a, b, {==}, h)

def mul.le.r(k: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      {==}
    case 1n++p:
      Li.lin([a, b, Nat.mul(p, a), Nat.mul(p, b)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==},
        (h, (mul.le.r(p, a, b, h), {==})))

def len.fit.of(+s: Nat, +x: Nat, +b: U32, +c: U32, +a: U32, +d: U32, +lim: U32,
  hs: Le(s, U32.to_nat(b)),
  hx: Le(x, Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), s))),
  ea: {U32.to_nat(a) == Nms.n60000() : Nat},
  hmul: {Nat.mul(Nms.n256(), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hadd: {Nat.add(U32.to_nat(a), U32.to_nat(c)) == U32.to_nat(d) : Nat},
  hle: {U32.is_le(d, lim) == True{} : Bool}) ->
  Le(x, U32.to_nat(lim)):
  +hd : Le(Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), U32.to_nat(b))), U32.to_nat(d)) =
    %ea : Le(Nat.add(_, Nat.mul(Nms.n256(), U32.to_nat(b))), U32.to_nat(d))
    %Equal.sym(Nat, Nat.mul(Nms.n256(), U32.to_nat(b)), U32.to_nat(c), hmul) : Le(Nat.add(U32.to_nat(a), _), U32.to_nat(d))
    Li.eq.le(Nat.add(U32.to_nat(a), U32.to_nat(c)), U32.to_nat(d), hadd)
  +h1 = add.le.r(Nms.n60000(), Nat.mul(Nms.n256(), s), Nat.mul(Nms.n256(), U32.to_nat(b)), mul.le.r(Nms.n256(), s, U32.to_nat(b), hs))
  +h2 = K.le.trans(x, Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), s)), Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), U32.to_nat(b))), hx, h1)
  +h3 = K.le.trans(x, Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), U32.to_nat(b))), U32.to_nat(d), h2, hd)
  K.le.trans(x, U32.to_nat(d), U32.to_nat(lim), h3, Q.le.nat(d, lim, hle))

def top.fit.of(+s: Nat, +t: Nat, +b: U32, +c: U32, +a: U32, +d: U32, +e: U32, +cap: U32,
  hs: Le(s, U32.to_nat(b)),
  ht: Le(Nat.mul(Nms.n16(), t), Nat.add(Nat.mul(Nms.n64(), s), Nms.n5256())),
  ea: {U32.to_nat(a) == Nms.n5256() : Nat},
  hmul1: {Nat.mul(Nms.n64(), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hadd: {Nat.add(U32.to_nat(c), U32.to_nat(a)) == U32.to_nat(d) : Nat},
  hmul2: {Nat.mul(Nms.n16(), U32.to_nat(cap)) == U32.to_nat(e) : Nat},
  hle: {U32.is_le(d, e) == True{} : Bool}) ->
  Le(t, U32.to_nat(cap)):
  +hd : Le(Nat.add(Nat.mul(Nms.n64(), U32.to_nat(b)), Nms.n5256()), U32.to_nat(d)) =
    %ea : Le(Nat.add(Nat.mul(Nms.n64(), U32.to_nat(b)), _), U32.to_nat(d))
    %Equal.sym(Nat, Nat.mul(Nms.n64(), U32.to_nat(b)), U32.to_nat(c), hmul1) : Le(Nat.add(_, U32.to_nat(a)), U32.to_nat(d))
    Li.eq.le(Nat.add(U32.to_nat(c), U32.to_nat(a)), U32.to_nat(d), hadd)
  +h1 = add.le.l(Nat.mul(Nms.n64(), s), Nat.mul(Nms.n64(), U32.to_nat(b)), Nms.n5256(), mul.le.r(Nms.n64(), s, U32.to_nat(b), hs))
  +h2 = K.le.trans(Nat.mul(Nms.n16(), t), Nat.add(Nat.mul(Nms.n64(), s), Nms.n5256()), Nat.add(Nat.mul(Nms.n64(), U32.to_nat(b)), Nms.n5256()), ht, h1)
  +h3 = K.le.trans(Nat.mul(Nms.n16(), t), Nat.add(Nat.mul(Nms.n64(), U32.to_nat(b)), Nms.n5256()), U32.to_nat(d), h2, hd)
  +h16 : Le(Nat.mul(Nms.n16(), t), Nat.mul(Nms.n16(), U32.to_nat(cap))) =
    %Equal.sym(Nat, Nat.mul(Nms.n16(), U32.to_nat(cap)), U32.to_nat(e), hmul2) : Le(Nat.mul(Nms.n16(), t), _)
    K.le.trans(Nat.mul(Nms.n16(), t), U32.to_nat(d), U32.to_nat(e), h3, Q.le.nat(d, e, hle))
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
  Li.lin([f, Fr.Wait(ds), Ft.Cap(v), Fm.Arms(v), Pg.Form.size.term(v)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{2n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, {==}, (h1, (wait.le2(ds), (h2, {==}))))

def fun.args.len.le(+d: Bool, r: Maybe<&2, List<&2, Bool>>) -> Le(List.length(&2, Bool, Fc.Flags.first(d, r)), Nms.n19()):
  match r:
    case Some{Con{_, +ds}}:
      K.p2.fst(Le(List.length(&2, Bool, Fc.Flags.take(Nms.n18(), ds)), Nms.n18()), Le(List.length(&2, Bool, Fc.Flags.take(Nms.n18(), ds)), List.length(&2, Bool, ds)), take.few(Nms.n18(), ds))
    case Some{Nil{}}:
      {==}
    case None{}:
      {==}

def fun.side.len.le(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Nat) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(True{}, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)))),
     Nat.add(Nms.n19(), Pg.Form.size.term(v))):
  match s:
    case Nt.Side.call{}:
      +dead = Nv.Term.is_dead_fun(v)
      +ds = Fc.Def.args(True{}, v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.call(ns, ds, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      Li.lin([Pg.Form.size.term(v)], Nil{}, Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{0n}}, {==}, {==})
    case Nt.Side.value{}:
      +dead = Nv.Term.is_dead_fun(v)
      +ds = Fc.Def.args(True{}, v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.value(ds, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      +el = Equal.trans(Nat, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), Fc2.Len(Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Bool, ds),
        Equal.sym(Nat, Fc2.Len(Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), fc2.len.eq(Fa.Vals.blocks(ds, k, 0n, ds))),
        Fd.value.len(ds, k, 0n, ds))
      %Equal.sym(Nat, List.length(&2, Fl.Block, Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Bool, ds), el) :
        Le(_, Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      Li.lin([List.length(&2, Bool, ds), Pg.Form.size.term(v)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nms.n19()}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{1n}}, {==}, (fun.args.len.le(dead, Fc.Term.flags(v)), {==}))
    case Nt.Side.tree{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Plb.Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, Plb.def.with.fun(fd, k, dead, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.tree(ns, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      +oc = Plb.code.only.with(fd, c0, Plb.Names(v), Plb.body.only(sg, k, v, [Nv.Pend.arg{False{}}]))
      +h1 : Le(Fc2.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, Ff.Code.funs(w))) =
        K.p2.snd(Fs2.Blocks.only(Fa.Def.tree(ns, dw), Plb.Names(v)), Le(Fc2.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, Ff.Code.funs(w))),
          Fd.tree(ns, k, dead, w, Plb.Names(v), Plb.names.quans(v), oc))
      +h2 = body.funs.le(sg, k, v, [Nv.Pend.arg{False{}}])
      %fc2.len.eq(Fa.Def.tree(ns, dw)) : Le(_, Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      Li.lin([Fc2.Len(Fa.Def.tree(ns, dw)), Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{3n}}, {==},
        (h1, (Li.eq.le(Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), code.funs.with(fd, c0)), (h2, {==}))))

def run.side.len.le(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(False{}, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)))),
     Nat.add(Nms.n19(), Pg.Form.size.term(v))):
  match s:
    case Nt.Side.call{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.call(ns, Nil{}, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      +oc = Plb.code.only.with(fd, c0, Plb.Names(v), Plb.body.only(sg, k, v, Nil{}))
      +h1 : Le(Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+Ff.Code.funs(w)) =
        K.p2.snd(Fs2.Blocks.only(Fa.Def.call(ns, Nil{}, dw), Plb.Names(v)), Le(Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+Ff.Code.funs(w)),
          Fd.run(ns, k, w, Plb.Names(v), oc))
      +h2 = body.funs.le(sg, k, v, Nil{})
      %fc2.len.eq(Fa.Def.call(ns, Nil{}, dw)) : Le(_, Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      Li.lin([Fc2.Len(Fa.Def.call(ns, Nil{}, dw)), Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{3n}}, {==},
        (h1, (Li.eq.le(Ff.Code.funs(Who.Code.with(fd, c0)), Ff.Code.funs(c0), code.funs.with(fd, c0)), (h2, {==}))))
    case Nt.Side.value{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.value(Nil{}, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      {==}
    case Nt.Side.tree{}:
      +c0 = Plb.Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, Plb.def.with.run(fd, k, c0)) :
        Le(List.length(&2, Fl.Block, Fa.Def.tree(ns, _)), Nat.add(Nms.n19(), Pg.Form.size.term(v)))
      {==}

def def.blocks.len.of(takes: Bool, a: Maybe<&2, Nat>, +s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  Le(List.length(&2, Fl.Block, Pl.Side.blocks(s, ns, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v)))),
     Nat.add(Nms.n19(), Pg.Form.size.term(v))):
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
  Le(List.length(&2, Fl.Block, Def.blocks.plain(all, s, Cf.core(k, v))), Nat.add(Nms.n19(), Pg.Form.size.term(v))):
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
      (%fn.eq.home(f1, f2, eq) : {Nt.Home.is_eq(Bp.Fn.home(f1), _) == True{} : Bool}; Same.home.refl(Bp.Fn.home(f1)))), hne))

def fn.ne.of.lt(+f1: Nt.Fn, +f2: Nt.Fn, hlt: {Nat.is_lt(FnIdx(f1), FnIdx(f2)) == True{} : Bool}) ->
  {f1 != f2 : Nt.Fn}:
  eq => K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(FnIdx(f1), FnIdx(f2)), False{},
    Equal.sym(Bool, Nat.is_eq(FnIdx(f1), FnIdx(f2)), True{},
      (%Equal.cong(Nt.Fn, Nat, f => FnIdx(f), f1, f2, eq) : {Nat.is_eq(FnIdx(f1), _) == True{} : Bool}; K.eq.refl(FnIdx(f1)))),
    K.lt.ne(FnIdx(f1), FnIdx(f2), hlt)))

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

def home.fn.valid(h: Nt.Home, +u: Nat, hf: {N.fits(Nms.n24(), u) == True{} : Bool}) -> {Nu.Fn.valid(Nt.Home.fn(h, u)) == True{} : Bool}:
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
         fn.ne.of.home(f, g, Wn.home.ne(Bp.Fn.home(g), Bp.Fn.home(f), Nt.Home.is_eq(Bp.Fn.home(f), Bp.Fn.home(g)), {==}, hne))),
       key_absent.of.home(rest, f, hfv, hv_r, ha_r))

def key_absent.of.rt_lt(bs: List<&2, Cd.Body>, +u: Nat, +bound: Nat,
  +hfv: {N.fits(Nms.n24(), u) == True{} : Bool}, +hle: Le(bound, u),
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
  +hfv: {N.fits(Nms.n24(), u) == True{} : Bool}, +hlt: {Nat.is_lt(u, bound) == True{} : Bool},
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
      (Same.fn.eq(fn, Nt.Home.fn(h, u), K.and.l(Nt.Fn.is_eq(fn, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), h1)),
       K.and.r(Nt.Fn.is_eq(fn, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), h1))

def funs.are_of.key_absent_lt(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u0: Nat, +u1: Nat, +lim: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, h, u1) == True{} : Bool},
  +hlt: {Nat.is_lt(u0, u1) == True{} : Bool},
  +hfit_u0: {N.fits(Nms.n24(), u0) == True{} : Bool},
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool},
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
      +hfit_u1 : {N.fits(Nms.n24(), u1) == True{} : Bool} =
        N.fits.le(Nms.n24(), u1, lim,
          Li.lin([u1, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
            Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hb0, {==})), hfit_lim)
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Home.fn(h, u1) : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Home.fn(h, u1), fun.body.fn(f), heq_fn)
      +hb1 : Le(Nat.add(1n+u1, List.length(&2, Nt.Fun, rest)), lim) =
        Li.lin([u1, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hb0, {==}))
      hne_u : {Nt.Home.fn(h, u0) != Nt.Home.fn(h, u1) : Nt.Fn} =
        fn.ne.of.lt(Nt.Home.fn(h, u0), Nt.Home.fn(h, u1),
          (%Equal.sym(Nat, FnIdx(Nt.Home.fn(h, u0)), u0, home.fn.idx(h, u0)) : {Nat.is_lt(_, FnIdx(Nt.Home.fn(h, u1))) == True{} : Bool};
           %Equal.sym(Nat, FnIdx(Nt.Home.fn(h, u1)), u1, home.fn.idx(h, u1)) : {Nat.is_lt(u0, _) == True{} : Bool}; hlt))
      +hkne = Nu.fn.key.ne(Nt.Home.fn(h, u0), Nt.Home.fn(h, u1), home.fn.valid(h, u0, hfit_u0), home.fn.valid(h, u1, hfit_u1), hne_u)
      ka.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, base), Lk.Fn.key(Nt.Home.fn(h, u0)), Nt.Home.fn(h, u1), ef, hkne,
        funs.are_of.key_absent_lt(rest, h, u0, 1n+u1, lim, base, hr, K.lt.succ(u0, u1, hlt), hfit_u0, hfit_lim, hb1, hbase))

def funs.are_of.distinct.home(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u0: Nat, +lim: Nat, +base: List<&2, Cd.Body>,
  +hof: {Nt.Fun.are_of(fs, h, u0) == True{} : Bool},
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool},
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
      +hfit_u0 : {N.fits(Nms.n24(), u0) == True{} : Bool} =
        N.fits.le(Nms.n24(), u0, lim,
          Li.lin([u0, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
            Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hb0, {==})), hfit_lim)
      +hb1 : Le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), lim) =
        Li.lin([u0, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hb0, {==}))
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
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool},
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
      +hfit_u0 : {N.fits(Nms.n24(), u0) == True{} : Bool} =
        N.fits.le(Nms.n24(), u0, lim,
          Li.lin([u0, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
            Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (hb0, {==})), hfit_lim)
      +hb1 : Le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), lim) =
        Li.lin([u0, List.length(&2, Nt.Fun, rest), lim], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hb0, {==}))
      +ef : {Body.fn(Cd.Fun.body(f)) == Nt.Fn.rt{u0} : Nt.Fn} =
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn)
      +hrec = funs.are_of.distinct.rt_ge(rest, 1n+u0, lim, base, hr, hfit_lim, hb1, hdk, hv, hge)
      +hdk_r = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hv_r = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(rest, base)), AllValid(Ls.Funs.bodies(rest, base)), hrec)
      +hlt0 : {Nat.is_lt(u0, lim) == True{} : Bool} =
        K.le.lt(u0, lim, Li.lin([u0, List.length(&2, Nt.Fun, rest), lim],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hb0, {==})))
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
        Li.lin([u0, List.length(&2, Nt.Fun, rest), bound], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hb0, {==}))
      +hlt0 : {Nat.is_lt(u0, bound) == True{} : Bool} =
        K.le.lt(u0, bound, Li.lin([u0, List.length(&2, Nt.Fun, rest), bound],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hb0, {==})))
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

def rt.len(+y: Rt.Layout) -> {List.length(&2, Nt.Fun, Rt.Runtime.funs.of(y)) == Nms.n127() : Nat}:
  {==}

def start.are_of.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  K.P2({Nt.Fun.are_of(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nt.Home.rt{}, Nms.n127()) == True{} : Bool},
       {List.length(&2, Nt.Fun, Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}], Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}}))) == 2n : Nat}):
  match g:
    case Some{Nv.Sig.fun{_}}:
      ({==}, {==})
    case Some{Nv.Sig.run{}}:
      ({==}, {==})
    case None{}:
      ({==}, {==})

def start.are_of(+ds: List<&2, Bk.Def>) ->
  K.P2({Nt.Fun.are_of(Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Nt.Home.rt{}, Nms.n127()) == True{} : Bool},
       {List.length(&2, Nt.Fun, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds)))) == 2n : Nat}):
  start.are_of.of(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), Nv.Sigs.of(ds)),
    Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), [Pg.Program.name.main()], Bd.Known.ifaces(Bd.Known.of(~Tune.limits(), 0n, ds)))))

def base.distinct.of(+rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>,
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_len: {List.length(&2, Nt.Fun, rs) == Nms.n127() : Nat},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, Nms.n127()) == True{} : Bool},
  +hs_len: {List.length(&2, Nt.Fun, sf) == 2n : Nat}) ->
  K.P2(Nu.DistinctKeys(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
    K.P2(AllValid(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
      RtLt(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), Nms.n129()))):
  +s_bs = Ls.Funs.bodies(sf, Nil{})
  +hs_le : Le(Nat.add(Nms.n127(), List.length(&2, Nt.Fun, sf)), Nms.n129()) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, sf), 2n, hs_len) : Le(Nat.add(Nms.n127(), _), Nms.n129()); {==})
  +hs_d = funs.are_of.distinct.home(sf, Nt.Home.rt{}, Nms.n127(), Nms.n129(), Nil{}, hs_of, {==}, hs_le, Unit{}, Unit{}, Unit{})
  +hs_dk = K.p2.fst(Nu.DistinctKeys(s_bs), AllValid(s_bs), hs_d)
  +hs_v = K.p2.snd(Nu.DistinctKeys(s_bs), AllValid(s_bs), hs_d)
  +hs_rt = funs.are_of.rt_lt.rt(sf, Nms.n127(), Nms.n129(), Nil{}, hs_of, hs_le, Unit{})
  +hs_ge = funs.are_of.rt_ge.rt(sf, Nms.n127(), Nms.n127(), Nil{}, hs_of, {==}, Unit{})
  +hr_le127 : Le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), Nms.n127()) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), Nms.n127(), hr_len) : Le(_, Nms.n127()); {==})
  +hr_le129 : Le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), Nms.n129()) =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), Nms.n127(), hr_len) : Le(_, Nms.n129()); {==})
  +hr_d = funs.are_of.distinct.rt_ge(rs, 0n, Nms.n127(), s_bs, hr_of, {==}, hr_le127, hs_dk, hs_v, hs_ge)
  +hr_dk = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(rs, s_bs)), AllValid(Ls.Funs.bodies(rs, s_bs)), hr_d)
  +hr_v = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(rs, s_bs)), AllValid(Ls.Funs.bodies(rs, s_bs)), hr_d)
  +hr_rt = funs.are_of.rt_lt.rt(rs, 0n, Nms.n129(), s_bs, hr_of, hr_le129, hs_rt)
  (hr_dk, (hr_v, hr_rt))

def base.home_absent.of(+rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>,
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, Nms.n127()) == True{} : Bool}) ->
  HomeAbsent(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), Nt.Home.def{s, k}):
  funs.are_of.home_absent(rs, Nt.Home.rt{}, 0n, Nt.Home.def{s, k}, Ls.Funs.bodies(sf, Nil{}), hr_of, {==},
    funs.are_of.home_absent(sf, Nt.Home.rt{}, Nms.n127(), Nt.Home.def{s, k}, Nil{}, hs_of, {==}, Unit{}))

def parts.home_absent.step(m: Maybe<Bk.Term>, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +h2: Nt.Home,
  +eg: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  +hne: {Nt.Home.is_eq(Nt.Home.def{s, k}, h2) == False{} : Bool},
  hrest: HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), h2)) ->
  HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), h2):
  match m eg:
    case None{} eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), h2)
      hrest
    case Some{+v} eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, all), s, d0)
      +eb = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(~Tune.limits(), bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(~Tune.limits(), z), bs_def, bs, eb),
          Pe.side(~Tune.limits(), s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +hof : {Nt.Fun.are_of(fs, Nt.Home.def{s, k}, 0n) == True{} : Bool} =
        (%Equal.sym(List<&2, Nt.Fun>, fs, Sl.Blocks.each(bs), ef) : {Nt.Fun.are_of(_, Nt.Home.def{s, k}, 0n) == True{} : Bool};
         blocks.each.are_of(bs, Nt.Home.def{s, k}, 0n, Who.names(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), d0)))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), h2)
      funs.are_of.home_absent(fs, Nt.Home.def{s, k}, 0n, h2,
        Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), hof, hne, hrest)

def parts.home_absent(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +base: List<&2, Cd.Body>, +h2: Nt.Home,
  +hn: {Bp.Homes.has(hs, h2) == False{} : Bool},
  hbase: HomeAbsent(base, h2)) ->
  HomeAbsent(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), h2):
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
  +hsz: Le(Nat.add(Nms.n19(), Pg.Form.size.defs(all)), lim),
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool},
  +hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  +hrest: K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), Nms.n129()))),
  hbase_abs: HomeAbsent(base, Nt.Home.def{s, k})) ->
  K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), Con{Nt.Home.def{s, k}, rest}, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base), Nms.n129()))):
  match m em eg:
    case None{} _ eg0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), None{}, eg0) :
        K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)),
          K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)),
            RtLt(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), Nms.n129())))
      hrest
    case Some{+v} em0 eg0:
      +d0 = Cf.core(k, v)
      +bs = Def.blocks.plain(all, s, d0)
      +bs_def = Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, all), s, d0)
      +eb = def.blocks.eq(s, all, k, v, eg0)
      +fs = Sl.Home.funs(~Tune.limits(), bs_def)
      +cd = Who.Def.with(Bw.Book.found(all), Nv.Def.code(Nv.Sigs.of(all), d0))
      +ef : {fs == Sl.Blocks.each(bs) : List<&2, Nt.Fun>} =
        Equal.trans(List<&2, Nt.Fun>, fs, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs),
          Equal.cong(List<&2, Fl.Block>, List<&2, Nt.Fun>, z => Sl.Home.funs(~Tune.limits(), z), bs_def, bs, eb),
          Pe.side(~Tune.limits(), s, Tab(s, all, k, v), Pl.Def.args(d0), cd))
      +hof : {Nt.Fun.are_of(fs, Nt.Home.def{s, k}, 0n) == True{} : Bool} =
        (%Equal.sym(List<&2, Nt.Fun>, fs, Sl.Blocks.each(bs), ef) : {Nt.Fun.are_of(_, Nt.Home.def{s, k}, 0n) == True{} : Bool};
         blocks.each.are_of(bs, Nt.Home.def{s, k}, 0n, Who.names(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), d0)))
      +elen : {List.length(&2, Nt.Fun, fs) == List.length(&2, Fl.Block, bs) : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Fun, fs), List.length(&2, Nt.Fun, Sl.Blocks.each(bs)), List.length(&2, Fl.Block, bs),
          Equal.cong(List<&2, Nt.Fun>, Nat, xs => List.length(&2, Nt.Fun, xs), fs, Sl.Blocks.each(bs), ef),
          blocks.each.len.eq(bs))
      +hlen_lim : Le(List.length(&2, Nt.Fun, fs), lim) =
        (%Equal.sym(Nat, List.length(&2, Nt.Fun, fs), List.length(&2, Fl.Block, bs), elen) : Le(_, lim);
         Li.lin([List.length(&2, Fl.Block, bs), Pg.Form.size.term(v), List.length(&2, Word(8n), k), Pg.Form.size.defs(all), lim],
           [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{1n}}},
            Li.Hy{1n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nms.n72(), Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}, Li.Ex.v{3n}},
            Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
           Li.Ex.v{0n}, Li.Ex.v{4n}, {==}, (def.blocks.len.le(all, s, k, v), (book.get.size(all, k, v, em0), (hsz, {==})))))
      +rest_bs = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), base)
      +hdk_r = K.p2.fst(Nu.DistinctKeys(rest_bs), K.P2(AllValid(rest_bs), RtLt(rest_bs, Nms.n129())), hrest)
      +hr2 = K.p2.snd(Nu.DistinctKeys(rest_bs), K.P2(AllValid(rest_bs), RtLt(rest_bs, Nms.n129())), hrest)
      +hv_r = K.p2.fst(AllValid(rest_bs), RtLt(rest_bs, Nms.n129()), hr2)
      +hrt_r = K.p2.snd(AllValid(rest_bs), RtLt(rest_bs, Nms.n129()), hr2)
      +hha = parts.home_absent(all, rest, base, Nt.Home.def{s, k}, hn, hbase_abs)
      +hd = funs.are_of.distinct.home(fs, Nt.Home.def{s, k}, 0n, lim, rest_bs, hof, hfit_lim, hlen_lim, hdk_r, hv_r, hha)
      +hdk = K.p2.fst(Nu.DistinctKeys(Ls.Funs.bodies(fs, rest_bs)), AllValid(Ls.Funs.bodies(fs, rest_bs)), hd)
      +hv = K.p2.snd(Nu.DistinctKeys(Ls.Funs.bodies(fs, rest_bs)), AllValid(Ls.Funs.bodies(fs, rest_bs)), hd)
      +hrt = funs.are_of.rt_lt.def(fs, s, k, 0n, Nms.n129(), rest_bs, hof, hrt_r)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(all)), Some{d0}, eg0) :
        K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)),
          K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base)),
            RtLt(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), _, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), 0n, all), Bp.Homes.parts(~Tune.limits(), rest, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all)))), base), Nms.n129())))
      (hdk, (hv, hrt))

def parts.distinct(+all: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +rs: List<&2, Nt.Fun>, +sf: List<&2, Nt.Fun>, +lim: Nat,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +hsz: Le(Nat.add(Nms.n19(), Pg.Form.size.defs(all)), lim),
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hs_of: {Nt.Fun.are_of(sf, Nt.Home.rt{}, Nms.n127()) == True{} : Bool},
  hbase: K.P2(Nu.DistinctKeys(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
    K.P2(AllValid(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))),
      RtLt(Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})), Nms.n129())))) ->
  K.P2(Nu.DistinctKeys(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})))),
    K.P2(AllValid(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{})))),
      RtLt(Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(all), Bd.Known.of(~Tune.limits(), 0n, all))), Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))), Nms.n129()))):
  match hs once:
    case Nil{} _:
      hbase
    case Con{Nt.Home.rt{}, +rest} h0:
      parts.distinct(all, rest, rs, sf, lim, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0), hsz, hfit_lim, hr_of, hs_of, hbase)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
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
  +hr_len: {List.length(&2, Nt.Fun, rs) == Nms.n127() : Nat},
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +hsz: Le(Nat.add(Nms.n19(), Pg.Form.size.defs(ds)), lim),
  +hfit_lim: {N.fits(Nms.n24(), lim) == True{} : Bool}) ->
  {Lk.Places.distinct(Con{b_boot, Con{b_turn, Ls.Source.bodies(Rp.Source{rs, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})}}, Nm.Trie.empty{}) == True{} : Bool}:
  +sf = Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds)))
  +hs_both = start.are_of(ds)
  +hs_of = K.p2.fst({Nt.Fun.are_of(sf, Nt.Home.rt{}, Nms.n127()) == True{} : Bool}, {List.length(&2, Nt.Fun, sf) == 2n : Nat}, hs_both)
  +hs_len = K.p2.snd({Nt.Fun.are_of(sf, Nt.Home.rt{}, Nms.n127()) == True{} : Bool}, {List.length(&2, Nt.Fun, sf) == 2n : Nat}, hs_both)
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))
  +pb = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))), base)
  +hp = parts.distinct(ds, hs, rs, sf, lim, once, hsz, hfit_lim, hr_of, hs_of, base.distinct.of(rs, sf, hr_of, hr_len, hs_of, hs_len))
  +hp_dk = K.p2.fst(Nu.DistinctKeys(pb), K.P2(AllValid(pb), RtLt(pb, Nms.n129())), hp)
  +hp_r = K.p2.snd(Nu.DistinctKeys(pb), K.P2(AllValid(pb), RtLt(pb, Nms.n129())), hp)
  +hp_v = K.p2.fst(AllValid(pb), RtLt(pb, Nms.n129()), hp_r)
  +hp_rt = K.p2.snd(AllValid(pb), RtLt(pb, Nms.n129()), hp_r)
  Po.keys.to.places.distinct(Con{b_boot, Con{b_turn, pb}},
    dk.boot_turn(b_boot, b_turn, pb, eb, et,
      key_absent.of.rt_lt(pb, Nms.n4000(), Nms.n129(), {==}, {==}, hp_v, hp_rt),
      key_absent.of.rt_lt(pb, Nms.n4001(), Nms.n129(), {==}, {==}, hp_v, hp_rt), hp_dk))

def size.plus19.le(+s: Nat, +a: U32, +b: U32, +c: U32,
  hs: Le(s, U32.to_nat(b)),
  ea: {U32.to_nat(a) == Nms.n19() : Nat},
  eadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}) -> Le(Nat.add(Nms.n19(), s), U32.to_nat(c)):
  +e19 : {Nat.add(Nms.n19(), U32.to_nat(b)) == U32.to_nat(c) : Nat} =
    (%ea : {Nat.add(_, U32.to_nat(b)) == U32.to_nat(c) : Nat}; eadd)
  %e19 : Le(Nat.add(Nms.n19(), s), _)
  Li.lin([s, U32.to_nat(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
    Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nms.n19()}, Li.Ex.v{1n}}, {==}, (hs, {==}))

def source.distinct(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +few: Le(Pg.Form.size.defs(ds), U32.to_nat(4186111)),
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  {Lk.Places.distinct(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})}}, Nm.Trie.empty{}) == True{} : Bool}:
  all.distinct.of(
    Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    Rt.Runtime.funs.of(y), ds, hs, U32.to_nat(4186130),
    out.body.fn(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    rt.are_of(y), rt.len(y), once,
    size.plus19.le(Pg.Form.size.defs(ds), 19, 4186111, 4186130, few, {==}, Plb.add.lit(19, 4186111, 4186130, {==}, {==})),
    Po.lt24.fits(4186130, {==}))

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
    Lb.Labels.none())) == True{} : Bool},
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
  +few_le: Le(Pg.Form.size.defs(ds), U32.to_nat(b0)),
  +eb0: {b0 == 4186111 : U32},
  +ea_top: {U32.to_nat(a_top) == Nms.n5256() : Nat},
  +hmul_top1: {Nat.mul(Nms.n64(), U32.to_nat(b0)) == U32.to_nat(c_top) : Nat},
  +hadd_top: {Nat.add(U32.to_nat(c_top), U32.to_nat(a_top)) == U32.to_nat(d_top) : Nat},
  +ecap: {Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215) == cap0 : U32},
  +hmul_top2: {Nat.mul(Nms.n16(), U32.to_nat(cap0)) == U32.to_nat(e_top) : Nat},
  +hle_top: {U32.is_le(d_top, e_top) == True{} : Bool},
  +ea_len: {U32.to_nat(a_len) == Nms.n60000() : Nat},
  +hmul_len: {Nat.mul(Nms.n256(), U32.to_nat(b0)) == U32.to_nat(c_len) : Nat},
  +hadd_len: {Nat.add(U32.to_nat(a_len), U32.to_nat(c_len)) == U32.to_nat(d_len) : Nat},
  +hle_len: {U32.is_le(d_len, lim) == True{} : Bool},
  +hle_66: {U32.is_le(b0, b_lab) == True{} : Bool},
  +ea_lab: {U32.to_nat(a_lab) == Nms.n8264() : Nat},
  +hadd_lab: {Nat.add(U32.to_nat(a_lab), U32.to_nat(b_lab)) == U32.to_nat(c_lab) : Nat},
  +hlt_lab: {U32.is_lt(c_lab, d_lab) == True{} : Bool},
  +hmul_lab: {Nat.mul(4n, U32.to_nat(lim_lab)) == U32.to_nat(d_lab) : Nat},
  +elim_lab: {lim_lab == 8388608 : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(St.Regs8(r0, r1, r2, r3, r4, r5, r6),
    Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}),
    most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +regs = St.Regs8(r0, r1, r2, r3, r4, r5, r6)
  +bs_src = Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})
  +hb0 = source.len.top(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, 0, once)
  +htop_src = K.p2.snd(Le(Nat.add(St.Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(regs, 0), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs_src}}), 5n), Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds)))),
    Le(Nat.mul(Nms.n16(), Lk.Bodies.top(bs_src, 8n)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())), hb0)
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  +hmul2 : {Nat.mul(Nms.n16(), U32.to_nat(cap)) == U32.to_nat(e_top) : Nat} =
    (%Equal.sym(U32, cap, cap0, ecap) : {Nat.mul(Nms.n16(), U32.to_nat(_)) == U32.to_nat(e_top) : Nat}; hmul_top2)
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
      Plb.labels.fit.eq(Lk.Labels.of(all_p, Lb.Labels.none()), lim_lab, elim_lab,
        Plb.source.labs.at(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, a_lab, b_lab, c_lab, d_lab, lim_lab, once, few_lab, ea_lab, hadd_lab, hlt_lab, hmul_lab)),
    +p => source.distinct(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, few_dis, once),
    +p =>
      +all_p : List<&2, Cd.Body> = Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs_src}}
      +hlen_src = K.p2.fst(Le(Nat.add(St.Bodies.len(all_p), 5n), Nat.add(Nms.n60000(), Nat.mul(Nms.n256(), Pg.Form.size.defs(ds)))),
        Le(Nat.mul(Nms.n16(), Lk.Bodies.top(bs_src, 8n)), Nat.add(Nat.mul(Nms.n64(), Pg.Form.size.defs(ds)), Nms.n5256())),
        source.len.top(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, p, once))
      le.to(Nat.add(St.Bodies.len(all_p), 5n), U32.to_nat(lim),
        len.fit.of(Pg.Form.size.defs(ds), Nat.add(St.Bodies.len(all_p), 5n), b0, c_len, a_len, d_len, lim,
          few_le, hlen_src, ea_len, hmul_len, hadd_len, hle_len)))

def mul.twice.l(k: Nat, +m: Nat, +b: Nat) -> {Nat.mul(Gn.Nat.twice(k, m), b) == Gn.Nat.twice(k, Nat.mul(m, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Su.mul.even(m, b) : {Nat.mul(Gn.Nat.twice(p, Nat.double(m)), b) == Gn.Nat.twice(p, _) : Nat}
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
    Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  (+hs, (+ok, +eb)) = wf
  +once = K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), 0n, ds, hs), Bd.Defs.of(ds)), ok)
  +regs = St.Regs8(r0, r1, r2, r3, r4, r5, r6)
  +bs_src = Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))})
  +ecap : {Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215) == 16777215 : U32} =
    (%Equal.sym(U32, most, Sb.Locals.most(), emost) : {Bool.pick(U32, U32.is_lt(_, 16777216), _, 16777215) == 16777215 : U32}; {==})
  +hle_lim : {U32.is_le(1071704416, lim) == True{} : Bool} =
    (%Equal.sym(U32, lim, Lk.Code.limit(), elim) : {U32.is_le(1071704416, _) == True{} : Bool}; {==})
  %Equal.sym(List<&2, Cd.Body>, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), bs_src, eb) :
    Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, _, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>
  plain.code.nums(r0, r1, r2, r3, r4, r5, r6, y, ds, hs, most, lim,
    4186111, 267911104, 5256, 267916360, 268435440, 16777215,
    1071644416, 60000, 1071704416,
    8264, 4186111, 4194375, 33554432, 8388608,
    once, le.of(Pg.Form.size.defs(ds), U32.to_nat(4186111), few), {==},
    {==}, mul.pow2.lit(6n, Nms.n64(), 4186111, 267911104, {==}, {==}, {==}), Plb.add.lit(267911104, 5256, 267916360, {==}, {==}),
    ecap, mul.pow2.lit(4n, Nms.n16(), 16777215, 268435440, {==}, {==}, {==}), {==},
    {==}, mul.pow2.lit(8n, Nms.n256(), 4186111, 1071644416, {==}, {==}, {==}), Plb.add.lit(60000, 1071644416, 1071704416, {==}, {==}), hle_lim,
    {==}, {==}, Plb.add.lit(8264, 4186111, 4194375, {==}, {==}), {==}, mul.pow2.lit(2n, 4n, 8388608, 33554432, {==}, {==}, {==}), {==})

def plain.code.box(+b: Lk.Box, +y: Rt.Layout, +ds: List<&2, Bk.Def>, +most: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))
  %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, bs, most), Lk.Program.code.with(Lk.Box.regs(b), bs, most, Lk.Box.limit(b)), St.program.code.box.def(b, bs, most)) :
    Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>
  St.regs.ok.shape(Lk.Box.regs(b), St.box.regs.ok(b),
    xs => Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, bs, most, Lk.Box.limit(b)) == Some{ws} : Maybe<&2, List<&2, U32>>}>,
    +r0 => +r1 => +r2 => +r3 => +r4 => +r5 => +r6 =>
      plain.code.go(r0, r1, r2, r3, r4, r5, r6, y, ds, most, Lk.Box.limit(b), few, emost, St.box.lim.eq(b), Wp.walk.from(Rt.Runtime.funs.of(y), 0n, ds)))

def plain.bytes.from(+b: Lk.Box, +rt: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +most: U32,
  h: Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{ws} : Maybe<&2, List<&2, U32>>}>) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  (+ws, ew) = h
  (Sb.Code.bytes.box(b, ws),
   (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most), Some{ws}, ew) :
     {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, xs => Sb.Code.bytes.box(b, xs), _) == Some{Sb.Code.bytes.box(b, ws)} : Maybe<&2, List<&2, Word(8n)>>}; {==}))

def plain.bytes.at(+b: Lk.Box, +y: Rt.Layout, +ds: List<&2, Bk.Def>, +most: U32,
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool},
  +emost: {most == Sb.Locals.most() : U32}) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Rt.Runtime.funs.of(y), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  plain.bytes.from(b, Rt.Runtime.funs.of(y), ds, most, plain.code.box(b, y, ds, most, few, emost))

def plain.bytes.subst(+b: Lk.Box, +rt1: List<&2, Nt.Fun>, +rt2: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +most: U32,
  e: {rt1 == rt2 : List<&2, Nt.Fun>},
  h: Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt2, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>) ->
  Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt1, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>:
  %Equal.sym(List<&2, Nt.Fun>, rt1, rt2, e) :
    Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>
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
  h: Sigma<&2, &2, List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>) ->
  Exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}):
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes(bs, Sb.Locals.most()), Sb.Bodies.bytes.of(Lk.Box{}, bs, Sb.Locals.most()), Wp.bodies.bytes.def(bs, Sb.Locals.most())) :
    Exists(List<&2, Word(8n)>, w => {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>})
  plain.bytes.exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes.of(Lk.Box{}, bs, Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, h)

# LAW: a book has a SPIR-V program of its plain code when it has at most 4,186,111 nodes
def Spb.program.plain(ds, few):
  eq.copy(Bool, Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)), True{}, few,
    Exists(List<&2, Word(8n)>, w => {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}),
    +few_m =>
      plain.bytes.def(ds,
        plain.bytes.subst(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Rt.Runtime.funs.of(Tune.layout()), ds, Sb.Locals.most(), Se.runtime.eq.at(~Tune.layout(), Tune.layout(), {==}),
          plain.bytes.at(Lk.Box{}, Tune.layout(), ds, Sb.Locals.most(), few_m, {==}))))
