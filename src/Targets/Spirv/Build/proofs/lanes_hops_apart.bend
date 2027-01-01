# A jump is no mark
# =================
#
# For Ways.hops.law of ./lanes_hops.bend. LEMMA jump: where the instruction of a jump is, the lane has no mark of many lanes and no list of starts, so it does not stay there (Stays of ./lanes_follow.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/live.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/tail.bend as Kn
import ./lanes_hops_turn.bend as Ht
import ./lanes_track.bend as Tr
import ../group.bend as Bg
import ./lanes_state.bend as S
import ./lanes_follow.bend as F

def no(+x: U32, +h: {U32.is_lt(U32.sub(x, 62), 3) == True{} : Bool}, e: {x == 189 : U32}) -> Empty:
  K.ff(Empty, (%e : {U32.is_lt(U32.sub(_, 62), 3) == True{} : Bool}; h))

def differ(-x: U32, h: {U32.is_eq(x, 189) == False{} : Bool}, e: {x == 189 : U32}) -> Empty:
  K.ft(Empty, (%e : {U32.is_eq(_, 189) == False{} : Bool}; h))

def mark(o: Ma.Op, z: Bool, h: {Isq.How.jumps(o) == True{} : Bool}, e: {Ma.Op.number(Bg.Op.mark(o, z)) == 189 : U32}) -> Empty:
  match o z h e:
    case Ma.Op.flo{+p} _ h0 e0:
      no(Ma.Op.number(Ma.Op.flo{p}), h0, e0)
    case Ma.Op.eq{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.eq{}), h0, e0)
    case Ma.Op.lt{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.lt{}), h0, e0)
    case Ma.Op.kind{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.kind{}), h0, e0)
    case Ma.Op.high{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.high{}), h0, e0)
    case Ma.Op.low{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.low{}), h0, e0)
    case Ma.Op.near{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.near{}), h0, e0)
    case Ma.Op.no{+p} _ h0 e0:
      no(Ma.Op.number(Ma.Op.no{p}), h0, e0)
    case Ma.Op.move{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.move{}), h0, e0)
    case Ma.Op.add{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.add{}), h0, e0)
    case Ma.Op.sub{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.sub{}), h0, e0)
    case Ma.Op.mul{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.mul{}), h0, e0)
    case Ma.Op.div{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.div{}), h0, e0)
    case Ma.Op.mod{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.mod{}), h0, e0)
    case Ma.Op.and{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.and{}), h0, e0)
    case Ma.Op.or{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.or{}), h0, e0)
    case Ma.Op.xor{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.xor{}), h0, e0)
    case Ma.Op.shl{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.shl{}), h0, e0)
    case Ma.Op.shr{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.shr{}), h0, e0)
    case Ma.Op.ones{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.ones{}), h0, e0)
    case Ma.Op.zeros{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.zeros{}), h0, e0)
    case Ma.Op.log{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.log{}), h0, e0)
    case Ma.Op.nat_add{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.nat_add{}), h0, e0)
    case Ma.Op.nat_mul{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.nat_mul{}), h0, e0)
    case Ma.Op.nat_sub{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.nat_sub{}), h0, e0)
    case Ma.Op.tag{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.tag{}), h0, e0)
    case Ma.Op.half{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.half{}), h0, e0)
    case Ma.Op.with_low{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.with_low{}), h0, e0)
    case Ma.Op.slot{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.slot{}), h0, e0)
    case Ma.Op.plus{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.plus{}), h0, e0)
    case Ma.Op.minus{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.minus{}), h0, e0)
    case Ma.Op.span{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.span{}), h0, e0)
    case Ma.Op.at{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.at{}), h0, e0)
    case Ma.Op.words{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.words{}), h0, e0)
    case Ma.Op.keep{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.keep{}), h0, e0)
    case Ma.Op.own{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.own{}), h0, e0)
    case Ma.Op.cons{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.cons{}), h0, e0)
    case Ma.Op.snoc{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.snoc{}), h0, e0)
    case Ma.Op.bool{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.bool{}), h0, e0)
    case Ma.Op.label{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.label{}), h0, e0)
    case Ma.Op.build{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.build{}), h0, e0)
    case Ma.Op.odd{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.odd{}), h0, e0)
    case Ma.Op.size{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.size{}), h0, e0)
    case Ma.Op.load{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.load{}), h0, e0)
    case Ma.Op.byte{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.byte{}), h0, e0)
    case Ma.Op.flat_get{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.flat_get{}), h0, e0)
    case Ma.Op.left{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.left{}), h0, e0)
    case Ma.Op.right{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.right{}), h0, e0)
    case Ma.Op.from{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.from{}), h0, e0)
    case Ma.Op.count{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.count{}), h0, e0)
    case Ma.Op.arr{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.arr{}), h0, e0)
    case Ma.Op.new{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.new{}), h0, e0)
    case Ma.Op.move_two{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.move_two{}), h0, e0)
    case Ma.Op.arg{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.arg{}), h0, e0)
    case Ma.Op.arg_two{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.arg_two{}), h0, e0)
    case Ma.Op.call_arg{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.call_arg{}), h0, e0)
    case Ma.Op.call_arg_two{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.call_arg_two{}), h0, e0)
    case Ma.Op.store{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.store{}), h0, e0)
    case Ma.Op.put{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.put{}), h0, e0)
    case Ma.Op.flat_set{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.flat_set{}), h0, e0)
    case Ma.Op.set{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.set{}), h0, e0)
    case Ma.Op.cell{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.cell{}), h0, e0)
    case Ma.Op.cell_two{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.cell_two{}), h0, e0)
    case Ma.Op.go{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.go{}), h0, e0)
    case Ma.Op.jump{} True{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump{}, True{})), {==}, e0)
    case Ma.Op.jump{} False{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump{}, False{})), {==}, e0)
    case Ma.Op.jump_one{} True{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump_one{}, True{})), {==}, e0)
    case Ma.Op.jump_one{} False{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump_one{}, False{})), {==}, e0)
    case Ma.Op.jump_two{} True{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump_two{}, True{})), {==}, e0)
    case Ma.Op.jump_two{} False{} _ e0:
      differ(Ma.Op.number(Bg.Op.mark(Ma.Op.jump_two{}, False{})), {==}, e0)
    case Ma.Op.goto{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.goto{}), h0, e0)
    case Ma.Op.goto_one{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.goto_one{}), h0, e0)
    case Ma.Op.call{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.call{}), h0, e0)
    case Ma.Op.call_one{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.call_one{}), h0, e0)
    case Ma.Op.return{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.return{}), h0, e0)
    case Ma.Op.host{} _ h0 e0:
      no(Ma.Op.number(Ma.Op.host{}), h0, e0)

def to(+o: Ma.Op, d: Cd.Word32, +z: Bool, +h: {Isq.How.jumps(o) == True{} : Bool}, e: {Ma.Op.number(Bg.Op.to(o, d, z)) == 189 : U32}) -> Empty:
  match d e:
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} e0:
      mark(o, z, h, e0)
    case Cd.Word32.fn{Nt.Fn.rt{_}} e0:
      no(Ma.Op.number(o), h, e0)
    case Cd.Word32.k{_} e0:
      no(Ma.Op.number(o), h, e0)
    case Cd.Word32.label{_} e0:
      no(Ma.Op.number(o), h, e0)
    case Cd.Word32.high{_, _} e0:
      no(Ma.Op.number(o), h, e0)

def goto(+x: U32, +h: {U32.is_lt(U32.sub(x, 65), 2) == True{} : Bool}, e: {x == 189 : U32}) -> Empty:
  K.ff(Empty, (%e : {U32.is_lt(U32.sub(_, 65), 2) == True{} : Bool}; h))

# the number of the instruction at pc, whose word is that of a mark
def number(+two: U32, +zo: Ck.Rule, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +r: {Me.Read(m, 3, pc) == Some{189} : Maybe<&2, U32>}, h: Mt.Ins(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> {n == 189 : U32}:
  (+c, (_, (_, (_, (_, ((a, _), ((+k, _), _))))))) = h
  +ce = {K.some.inj(U32, c, 189, Equal.trans(Maybe<&2, U32>, Some{c}, Me.Read(m, 3, pc), Some{189}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, pc), Some{c}, a), r)) : {c == 189 : U32}}
  Equal.sym(U32, 189, n, (%ce : {U32.and(_, 255) == n : U32}; k))

def how(w: Isq.How, +n: Lr.Nums, +two: U32, +zo: Ck.Rule, +m: Mm.Buffers, +pc: U32, +fp: U32, +r: {Me.Read(m, 3, pc) == Some{189} : Maybe<&2, U32>}, i: Isq.How.ins(w, n, two, zo, m, pc, fp)) -> Empty:
  match w i:
    case Isq.How.jump{+f, +some} Tuple{+o, Tuple{+e, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+ho, +j}}}}}}}:
      to(o, f, Lr.Marks.on(Lr.Nums.marks(n)), K.and.l(Isq.How.jumps(o), Bool.pick(Bool, some, Bool.not(U32.is_eq(Ma.Op.number(o), 62)), U32.is_eq(Ma.Op.number(o), 62)), ho), number(two, zo, m, pc, fp, Ma.Op.number(Lr.Op.here(n, o, f)), e, Lr.Number(n, f), xl, xh, yl, yh, r, j))
    case Isq.How.goto{_, _} Tuple{+op, Tuple{+e, Tuple{+d, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{Tuple{+ho, _}, Tuple{_, +j}}}}}}}}}:
      goto(op, ho, number(two, zo, m, pc, fp, op, e, d, xl, xh, yl, yh, r, j))

# The walk of the lane there
# --------------------------

def is.mark(x: Maybe<&2, U32>, y: Maybe<&2, U32>, h: {Mk.Is.mark(x, y) == True{} : Bool}) -> {x == Some{189} : Maybe<&2, U32>}:
  match x y h:
    case Some{+a} Some{+k} h0:
      %Equal.sym(U32, a, 189, Q.eq.of(a, 189, K.and.l(U32.is_eq(a, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), h0))) : {Some{_} == Some{189} : Maybe<&2, U32>}
      {==}
    case None{} _ h0:
      K.ff({None{} == Some{189} : Maybe<&2, U32>}, h0)
    case Some{+a} None{} h0:
      K.ff({Some{a} == Some{189} : Maybe<&2, U32>}, h0)

def stays(+v: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, h: F.Stays(v, d, d1)) -> {Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Maybe<&2, U32>}:
  match h:
    case Inl{+a}:
      is.mark(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)), a)
    case Inr{Tuple{_, Tuple{Tuple{Tuple{+a, _}, _}, _}}}:
      a

def pc.of(+us: Tr.Vs(), +pc: U32, +hp: S.Vars.has(us, Ma.Pc(), pc), d: S.Cpu, h: S.Vars.cpu(us, d)) -> {F.Cpu.pc(d) == pc : U32}:
  match d h:
    case S.Cpu{+pc2, _, _, _, _} Tuple{+a, _}:
      Ht.same(us, Ma.Pc(), pc2, pc, a, hp)

def jump(+w: Isq.How, +n: Lr.Nums, +t32: U32, +nr: Ck.Rule, +fp: U32, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +st: F.Stays(v, d, d1), c: Md.Cfg, j: Ht.Jumps.at(w, n, t32, nr, fp, c), me: F.Meets(two, most, waits, c, d, v)) -> Empty:
  match c j me:
    case Md.Cfg.on{+us, +m, _, _} Tuple{+pc, Tuple{Tuple{+hp, _}, +i}} Tuple{Tuple{_, Tuple{+cp, _}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e3, _}}}}}}}:
      +r = {stays(v, d, d1, st) : {Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Maybe<&2, U32>}}
      how(w, n, t32, nr, m, pc, fp, Equal.trans(Maybe<&2, U32>, Me.Read(m, 3, pc), Me.Read(v, 3, pc), Some{189}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 3, pc), Me.Read(m, 3, pc), Lb.same3.read(m, v, pc, e3)), (%pc.of(us, pc, hp, d, cp) : {Me.Read(v, 3, _) == Some{189} : Maybe<&2, U32>}; r)), i)
    case Md.Cfg.end{_} _ e:
      e
    case Md.Cfg.bad{} _ e:
      e

def at.fp(+w: Isq.How, +nr: Ck.Rule, +ev: I.Env, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +st: F.Stays(v, d, d1), +c: Md.Cfg, +me: F.Meets(two, most, waits, c, d, v), j: Hp.Ex(U32, fp => Ht.Jumps.at(w, I.Env.n(ev), I.Env.two(ev), nr, fp, c))) -> Empty:
  (+fp, +h) = j
  jump(w, I.Env.n(ev), I.Env.two(ev), nr, fp, two, most, waits, d, v, d1, st, c, h, me)

# LEMMA: a jump of a hop is at c
def at.start(+w: Isq.How, +nr: Ck.Rule, +ev: I.Env, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +st: F.Stays(v, d, d1), +c: Md.Cfg, i: Itq.Ins.at(w, nr, ev, c), me: F.Meets(two, most, waits, c, d, v)) -> Empty:
  at.fp(w, nr, ev, two, most, waits, d, v, d1, st, c, me, Ht.jumps.is(w, nr, ev, c, i))

def over.at(+m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +st: U32, o: Li.Other, h: F.Over(Md.Cfg.on{Li.Vars(Kn.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, st)) -> Empty:
  match o h:
    case Li.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{+a, _}:
      K.ff(Empty, a)

# LEMMA: and the dispatch is not over there
def over(+w: Isq.How, +nr: Ck.Rule, +ev: I.Env, +c: Md.Cfg, +st: U32, i: Itq.Ins.at(w, nr, ev, c), h: F.Over(c, st)) -> Empty:
  (+bank, (+m, (+pc, (+left, (+b, (+r, (((+o, +e), _), _))))))) = i
  over.at(m, left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, b, r, st, o, (%e : F.Over(_, st); h))
