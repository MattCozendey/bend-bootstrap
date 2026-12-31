# lanes: the module has the function that loads the words of a call
# =================================================================
#
# Back.go of ../../Machine/group.bend finds in a table of the module where Back.fn(i) of ../../../../Compiler/Runtime/lanes.bend is, the function that loads i words and goes to the next one. Table says that this table is there
# (Collects.body of ../group.bend). Loader of lanes_home_goes.bend then comes from the program that is loaded (Pr.Loaded).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../Link/proofs/exp.bend as Exx
import ../../Link/proofs/ins_step.bend as Inx
import ../../Link/proofs/layout.bend as Lyx
import ../../Link/proofs/session.bend as Sex
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_program.bend as Pr
import ../../Link/proofs/contracts.bend as Ic
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as SL2
import ../../Link/impl.bend as Lk
import ../../../shared/place.bend as PL
import ../../../shared/label.bend as LB

# The table
# ---------

def Fun(+i: Nat) -> Nt.Fn:
  Nt.Fn.rt{Rl.Back.fn(i)}

# n places from that of Back.fn(i) on, at the words tb + 42 + i of the code
def Places(n: Nat, +i: Nat, +nn: Lr.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, at => Gc.And(Lr.Place.at(nn, Fun(i), at), {Me.Read(v, 3, U32.add(tb, U32.add(U32.from_nat(i), 42))) == Some{at} : Maybe<&2, U32>})), Places(p, 1n+i, nn, tb, v))

def Table(+nn: Lr.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 3, 1) == Some{tb} : Maybe<&2, U32>}, Places(41n, 0n, nn, tb, v))

def Spot(+nn: Lr.Nums, +tb: U32, +v: Mm.Buffers, +i: Nat) -> Data:
  Hp.Ex(U32, at => Gc.And(Lr.Place.at(nn, Fun(i), at), {Me.Read(v, 3, U32.add(tb, U32.add(U32.from_nat(i), 42))) == Some{at} : Maybe<&2, U32>}))

def spot(n: Nat, +i: Nat, j: Nat, +nn: Lr.Nums, +tb: U32, +v: Mm.Buffers, lt: Gc.Le(1n+j, n), h: Places(n, i, nn, tb, v)) -> Spot(nn, tb, v, Nat.add(j, i)):
  match n j h:
    case 0n j0 _:
      K.ff(Spot(nn, tb, v, Nat.add(j0, i)), lt)
    case 1n+_ 0n Tuple{x, _}:
      x
    case 1n+p 1n+(+q) Tuple{_, more}:
      %K.add.succ(q, i) : Spot(nn, tb, v, _)
      spot(p, 1n+i, q, nn, tb, v, lt, more)

# The function
# ------------

def Loads(+i: Nat) -> Nt.Fun:
  Nt.Fun{Fun(i), 2n, Nt.Ins.goto{Rt.L(1n), Rt.Exp.loads(i, Rt.L(0n), 0n)}}

def mem(n: Nat, +i: Nat, j: Nat, lt: Gc.Le(1n+j, n)) -> Sex.FunMem(Loads(Nat.add(j, i)), Rl.Funs.back(n, i)):
  match n j:
    case 0n j0:
      K.ff(Sex.FunMem(Loads(Nat.add(j0, i)), Rl.Funs.back(0n, i)), lt)
    case 1n+_ 0n:
      Inl{{==}}
    case 1n+(+p) 1n+(+q):
      Inr{(%K.add.succ(q, i) : Sex.FunMem(Loads(_), Rl.Funs.back(p, 1n+i)); mem(p, 1n+i, q, lt))}

def mem.app(xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +x: Nt.Fun, h: Sex.FunMem(x, ys)) -> Sex.FunMem(x, List.append(&2, Nt.Fun, xs, ys)):
  match xs:
    case Nil{}:
      h
    case Con{_, rest}:
      Inr{mem.app(rest, ys, x, h)}

def mem.funs(+y: Rt.Layout, +i: Nat, +lt: Gc.Le(1n+i, 41n)) -> Sex.FunMem(Loads(i), Rl.Runtime.funs(y)):
  mem.app(Rl.Funs.of(Rt.Runtime.funs.of(y), y), Rl.Funs.back(41n, 0n), Loads(i), (%K.add.zero(i) : Sex.FunMem(Loads(_), Rl.Funs.back(41n, 0n)); mem(41n, 0n, i, lt)))

def loads.len(k: Nat, +e: Nt.Exp, +i: Nat) -> {List.length(&2, Nt.Exp, Rt.Exp.loads(k, e, i)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, Rt.Exp.loads(p, e, 1n+i)), p, loads.len(p, e, 1n+i))

def Out(+i: Nat) -> Cd.Out:
  Cd.Ins.code(Nt.Ins.goto{Rt.L(1n), Rt.Exp.loads(i, Rt.L(0n), 0n)}, 2n, Cd.Out{0, 2n, Nil{}})

def same.xs(o0: Cd.Out) -> {Exx.Out.xs(o0) == Lo.Out.xs(o0) : List<&2, Cd.Instr>}:
  match o0:
    case Cd.Out{_, _, _}:
      {==}

def count(+k: Nat, +ar: U32, +e: {1n+k == U32.to_nat(ar) : Nat}) -> {U32.from_nat(List.length(&2, Nt.Exp, Rt.Exp.loads(1n+k, Rt.L(0n), 0n))) == ar : U32}:
  %Equal.sym(Nat, List.length(&2, Nt.Exp, Rt.Exp.loads(1n+k, Rt.L(0n), 0n)), 1n+k, loads.len(1n+k, Rt.L(0n), 0n)) : {U32.from_nat(_) == ar : U32}
  %Equal.sym(Nat, 1n+k, U32.to_nat(ar), e) : {U32.from_nat(_) == ar : U32}
  Equal.trans(U32, U32.from_nat(U32.to_nat(ar)), Gr.U(U32.to_nat(ar)), ar, Nu.u32.from(U32.to_nat(ar)), Equal.sym(U32, ar, Gr.U(U32.to_nat(ar)), Fn.of(ar)))

# its instructions
def out.xs(+k: Nat, +ar: U32, +e: {1n+k == U32.to_nat(ar) : Nat}, +le: Gc.Le(1n+k, 1000n)) -> {Exx.Out.xs(Out(1n+k)) == Lo.Code(k, 0n, ar) : List<&2, Cd.Instr>}:
  %Equal.sym(U32, U32.from_nat(List.length(&2, Nt.Exp, Rt.Exp.loads(1n+k, Rt.L(0n), 0n))), ar, count(k, ar, e)) : {Exx.Out.xs(Cd.Goto.put(Rt.Exp.loads(1n+k, Rt.L(0n), 0n), Rt.L(1n), Cd.Word32.k{_}, 0n, 2n, Cd.Out{0, 2n, Nil{}})) == Lo.Code(k, 0n, ar) : List<&2, Cd.Instr>}
  Equal.trans(List<&2, Cd.Instr>, Exx.Out.xs(Cd.Goto.put(Rt.Exp.loads(1n+k, Rt.L(0n), 0n), Rt.L(1n), Cd.Word32.k{ar}, 0n, 2n, Cd.Out{0, 2n, Nil{}})), Lo.Out.xs(Cd.Goto.put(Rt.Exp.loads(1n+k, Rt.L(0n), 0n), Rt.L(1n), Cd.Word32.k{ar}, 0n, 2n, Cd.Out{0, 2n, Nil{}})), Lo.Code(k, 0n, ar), same.xs(Cd.Goto.put(Rt.Exp.loads(1n+k, Rt.L(0n), 0n), Rt.L(1n), Cd.Word32.k{ar}, 0n, 2n, Cd.Out{0, 2n, Nil{}})), Lo.code.is(k, 0n, ar, (%K.add.comm(1n, k) : Gc.Le(_, 1000n); le)))

# The marks of the program are not in it
# --------------------------------------

def Nx(+x: Cd.Ref, +y: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))

def marks(k: Nat, +i: Nat, +ar: U32, +ps: PL.Places, +ls: LB.Labels, +m1: Lr.Marks(), +m2: Lr.Marks(), +v: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Lo.Code(k, i, ar), Lr.Nums{ps, ls, m1}, v, pc, kc)) -> Bl.Block(Lo.Code(k, i, ar), Lr.Nums{ps, ls, m2}, v, pc, kc):
  match k h:
    case 0n Tuple{a, Tuple{b, Tuple{c, Tuple{d, _}}}}:
      (a, (b, (c, (d, Unit{}))))
    case 1n Tuple{a, Tuple{b, more}}:
      (a, (b, marks(0n, 1n+i, ar, ps, ls, m1, m2, v, U32.add(pc, 4), Nx(Cd.Ref.cell{0n, i}, Cd.Ref.any{}, pc, kc), more)))
    case 2n+(+j) Tuple{a, Tuple{b, Tuple{c, Tuple{d, more}}}}:
      (a, (b, (c, (d, marks(j, 2n+i, ar, ps, ls, m1, m2, v, U32.add(U32.add(pc, 4), 4), Nx(Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, U32.add(pc, 4), Nx(Cd.Ref.cell{0n, 1n+i}, Cd.Ref.any{}, pc, kc)), more)))))

# The program that is loaded
# --------------------------

def Body(+ps: PL.Places, +ls: LB.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, +i: Nat) -> Data:
  Hp.Ex(U32, at => Hp.Ex(U32, kc => Gc.And(Lr.Place.at(Lr.Nums{ps, ls, ms}, Fun(i), at), Bl.Block(Exx.Out.xs(Out(i)), Lr.Nums{ps, ls, ms}, v, U32.add(at, 1), kc))))

def lead(+i: Nat, +v: Mm.Buffers, +at: U32, +to: U32, h: Lyx.Lead(Fun(i), v, at, to)) -> {to == at : U32}:
  match h:
    case Inl{e}:
      e
    case Inr{Inl{Tuple{d, _}}}:
      K.ff({to == at : U32}, d)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{d, _}}}}}:
      K.ff({to == at : U32}, d)

def body.of(+i: Nat, +ps: PL.Places, +ls: LB.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, h: Sigma<&2, &2, U32, at_f => K.P2(Lr.Place.at(Lr.Nums{ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}}, Fun(i), at_f), K.P2(Fe.At(v, 3, at_f, U32.from_nat(2n)),
  Sigma<&2, &2, U32, to => K.P2(Lyx.Lead(Fun(i), v, at_f, to), Bl.Block(Exx.Out.xs(Out(i)), Lr.Nums{ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}}, v, U32.add(to, 1), Lyx.Block.end(U32.add(to, 1), Exx.Out.xs(Out(i)))))>))>) -> Body(ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}, v, i):
  match h:
    case (+at, (p, (_, (+to, (l, b))))):
      (at, (Lyx.Block.end(U32.add(to, 1), Exx.Out.xs(Out(i))), (p, (%lead(i, v, at, to, l) : Bl.Block(Exx.Out.xs(Out(i)), Lr.Nums{ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}}, v, U32.add(_, 1), Lyx.Block.end(U32.add(to, 1), Exx.Out.xs(Out(i)))); b))))

def num(+k: Nat, +ar: U32, +e: {1n+k == U32.to_nat(ar) : Nat}) -> {U32.from_nat(1n+k) == ar : U32}:
  %Equal.sym(Nat, 1n+k, U32.to_nat(ar), e) : {U32.from_nat(_) == ar : U32}
  Equal.trans(U32, U32.from_nat(U32.to_nat(ar)), Gr.U(U32.to_nat(ar)), ar, Nu.u32.from(U32.to_nat(ar)), Equal.sym(U32, ar, Gr.U(U32.to_nat(ar)), Fn.of(ar)))

def unpacked(+i: Nat, +ps: PL.Places, +ls: LB.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, h: Lyx.BodyIn(Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, v, Lyx.Fun.here(Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, Loads(i)))) -> Body(ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}, v, i):
  body.of(i, ps, ls, ms, v, Inx.body_in.unpack(Out(i), Fun(i), 2n, ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}, v, Inx.count_ok.ins_code(Nt.Ins.goto{Rt.L(1n), Rt.Exp.loads(i, Rt.L(0n), 0n)}, 2n, Cd.Out{0, 2n, Nil{}}, {==}), h))

def found(+i: Nat, +lt: Gc.Le(1n+i, 41n), +y: Rt.Layout, +st: List<&2, Fl.Block>, +qs: List<&2, Fs.Part>, +ds: List<&2, Nat>, +top: Nat, +ps: PL.Places, +ls: LB.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, h: Ic.ProgEnv(Pr.Source(y, st, qs), ds, top, ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}, v)) -> Gc.And(Gc.Le(8n, top), Body(ps, ls, Con{Lr.Mark.at{Fun(i)}, ms}, v, i)):
  match h:
    case (_, (t, (_, (_, (_, (_, (_, b))))))):
      +r = {Lyx.Funs.here(Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, SL2.Blocks.sel(st), Nil{}) : List<&2, Cd.Body>}
      (t, unpacked(i, ps, ls, ms, v, Sex.body.in.of.funs(Rl.Runtime.funs(y), r, Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, v, Loads(i), mem.funs(y, i, lt), Sex.bodies.in.drop.parts(Pr.Parts.both(qs), Lyx.Funs.here(Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, Rl.Runtime.funs(y), r), Lr.Nums{ps, ls, Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}, v, b))))

# in the program as the state has it
def Has(+nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +tb: U32, +ar: U32, +kk: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => Hp.Ex(U32, kc => Gc.And({Me.Read(v, 3, U32.add(tb, U32.add(ar, 42))) == Some{z} : Maybe<&2, U32>}, Gc.And(Gc.Le(3n, tp), Bl.Block(Lo.Code(kk, 0n, ar), nn, v, U32.add(z, 1), kc)))))

def has.of(+ps: PL.Places, +ls: LB.Labels, +m0: Lw.Marks(), +ms: Lw.Marks(), +m1: Lw.Marks(), +tp: Nat, +tb: U32, +ar: U32, +kk: Nat, +v: Mm.Buffers, +e: {1n+kk == U32.to_nat(ar) : Nat}, +le: Gc.Le(1n+kk, 1000n), s: Spot(Lr.Nums{ps, ls, m0}, tb, v, 1n+kk), h: Gc.And(Gc.Le(8n, tp), Body(ps, ls, m1, v, 1n+kk))) -> Has(Lr.Nums{ps, ls, ms}, ms, tp, tb, ar, kk, v):
  match s h:
    case Tuple{+z, Tuple{+p, r}} Tuple{t, Tuple{+at, Tuple{+kc, Tuple{+p2, b}}}}:
      +ez = {K.some.inj(U32, at, z, Equal.trans(Maybe<&2, U32>, Some{at}, PL.Places.get(ps, Lk.Fn.key(Fun(1n+kk)), 5), Some{z}, Equal.sym(Maybe<&2, U32>, PL.Places.get(ps, Lk.Fn.key(Fun(1n+kk)), 5), Some{at}, p2), p)) : {at == z : U32}}
      (z, (kc, ((%num(kk, ar, e) : {Me.Read(v, 3, U32.add(tb, U32.add(_, 42))) == Some{z} : Maybe<&2, U32>}; r), (K.le.trans(3n, 8n, tp, {==}, t), (%ez : Bl.Block(Lo.Code(kk, 0n, ar), Lr.Nums{ps, ls, ms}, v, U32.add(_, 1), kc); marks(kk, 0n, ar, ps, ls, m1, ms, v, U32.add(at, 1), kc, (%out.xs(kk, ar, e, le) : Bl.Block(_, Lr.Nums{ps, ls, m1}, v, U32.add(at, 1), kc); b)))))))

def small(+kk: Nat, h: Gc.Le(2n+kk, 41n)) -> Gc.Le(1n+kk, 1000n):
  K.le.trans(1n+kk, 41n, 1000n, K.le.trans(1n+kk, 2n+kk, 41n, K.le.right(1n, 1n+kk), h), {==})

def has(+q: Ss.Fix, +bb: S.Blocks(), nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +tb: U32, +ar: U32, +kk: Nat, +e: {1n+kk == U32.to_nat(ar) : Nat}, +le: Gc.Le(2n+kk, 41n), t: Table(nn, tb, v), h: Pr.Loaded(q, bb, nn, y, tp, two, ms, v)) -> Has(Lw.Marked(nn, ms), ms, tp, tb, ar, kk, v):
  match q nn t h:
    case Ss.Fix{_, _, _, +st, +qs} Lr.Nums{+ps, +ls, +m0} Tuple{_, t2} Tuple{_, Tuple{_, Tuple{_, Tuple{+ds, env}}}}:
      has.of(ps, ls, m0, ms, Con{Lr.Mark.at{Fun(1n+kk)}, ms}, tp, tb, ar, kk, v, e, small(kk, le), (%K.add.zero(1n+kk) : Spot(Lr.Nums{ps, ls, m0}, tb, v, _); spot(41n, 0n, 1n+kk, Lr.Nums{ps, ls, m0}, tb, v, le, t2)), found(1n+kk, le, y, st, qs, ds, tp, ps, ls, ms, v, env))

# LEMMA loader: what Goes.law asks of the module. z: the place that Back.go reads
def loader(+nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +tb: U32, +fw: U32, +ar: U32, +kk: Nat, +v: Mm.Buffers, +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e: {1n+kk == U32.to_nat(ar) : Nat}, +l1: Gc.Le(U32.to_nat(ar), tp), +le: Gc.Le(2n+kk, 41n), fe: Fe.At(v, 3, fw, ar), h: Has(Lw.Marked(nn, ms), ms, tp, tb, ar, kk, v)) ->
  Hp.Ex(U32, z => Hp.Ex(U32, kc => Gc.And({Me.Read(v, 3, U32.add(tb, U32.add(ar, 42))) == Some{z} : Maybe<&2, U32>}, Go.Loader(nn, tp, fw, ar, kk, z, kc, v)))):
  match h:
    case (+z, (+kc, (r, (t, b)))):
      (z, (kc, (r, (fe, (e, ((t, (l1, (%e : Gc.Le(_, 41n); K.le.trans(1n+kk, 2n+kk, 41n, K.le.right(1n, 1n+kk), le)))), (%Equal.sym(Lr.Nums, nn, Lw.Marked(nn, ms), en) : Bl.Block(Lo.Code(kk, 0n, ar), _, v, U32.add(z, 1), kc); b)))))))
