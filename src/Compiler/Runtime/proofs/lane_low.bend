# collector of a lane: code whose addresses are all low
# =====================================================
#
# The array functions name fixed addresses, those of the first words of the memory of arrays. All are below the places of any
# layout, so such code is the same with the places in registers.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_lin.bend as L
import ./gc_ops.bend as O
import ./gc_write.bend as Wr
import ./lane_regs.bend as Lr

# Addresses
# ---------

# the places of the layout are past the address k
def High(+y: Rt.Layout, +k: Nat) -> Data:
  Sp.And(Sp.Le(k, Rt.Layout.start(y)), Sp.And(Sp.Le(k, Rt.Layout.lim(y)), Sp.Le(k, Rt.Layout.old(y))))

def eq.no(b: Bool, +a: Nat, +k: Nat, +x: Nat, e: {b == True{} : Bool} -> {a == x : Nat}, +lt: {Nat.is_lt(a, k) == True{} : Bool}, +le: Sp.Le(k, x)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, L.le.cycle(a, a, K.le.trans(1n+a, k, a, K.lt.le(a, k, lt), (%Equal.sym(Nat, a, x, e({==})) : Sp.Le(k, _); le : Sp.Le(k, a))), K.le.refl(a)))
    case False{}:
      {==}

def is.no(+a: Nat, +k: Nat, +x: Nat, +lt: {Nat.is_lt(a, k) == True{} : Bool}, +le: Sp.Le(k, x)) -> {Nat.is_eq(a, x) == False{} : Bool}:
  eq.no(Nat.is_eq(a, x), a, k, x, e => K.eq.nat(a, x, e), lt, le)

def place.low(+a: Nat, +y: Rt.Layout, +k: Nat, +lt: {Nat.is_lt(a, k) == True{} : Bool}, h: High(y, k)) -> {Rl.Place.of(y, a) == Rt.A(a) : Nt.Exp}:
  (e1, (e2, e3)) = h
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.start(y)), False{}, is.no(a, k, Rt.Layout.start(y), lt, e1)) : {Rl.Place.if(_, Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a) == Rt.A(a) : Nt.Exp}
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.lim(y)), False{}, is.no(a, k, Rt.Layout.lim(y), lt, e2)) : {Rl.Place.if(False{}, _, Nat.is_eq(a, Rt.Layout.old(y)), a) == Rt.A(a) : Nt.Exp}
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.old(y)), False{}, is.no(a, k, Rt.Layout.old(y), lt, e3)) : {Rl.Place.if(False{}, False{}, _, a) == Rt.A(a) : Nt.Exp}
  {==}

def adr.low(+a: Nat, +y: Rt.Layout, +q: Lr.Places, +k: Nat, +lt: {Nat.is_lt(a, k) == True{} : Bool}, h: High(y, k)) -> {Lr.Adr.put(a, y, q) == a : Nat}:
  (e1, (e2, e3)) = h
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.start(y)), False{}, is.no(a, k, Rt.Layout.start(y), lt, e1)) : {Lr.Adr.if(_, Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, q) == a : Nat}
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.lim(y)), False{}, is.no(a, k, Rt.Layout.lim(y), lt, e2)) : {Lr.Adr.if(False{}, _, Nat.is_eq(a, Rt.Layout.old(y)), a, q) == a : Nat}
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.old(y)), False{}, is.no(a, k, Rt.Layout.old(y), lt, e3)) : {Lr.Adr.if(False{}, False{}, _, a, q) == a : Nat}
  {==}

# Code
# ----
#
# whether each address in it is below k

def Exp.is_low(e: Nt.Exp, +k: Nat) -> Bool:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{a}}:
      Nat.is_lt(a, k)
    case Nt.Exp.imm{_}:
      True{}
    case Nt.Exp.loc{_}:
      True{}
    case Nt.Exp.reg{_}:
      True{}
    case Nt.Exp.load{x, _}:
      Exp.is_low(x, k)
    case Nt.Exp.field{_, x, _}:
      Exp.is_low(x, k)
    case Nt.Exp.byte{x, z}:
      Bool.and(Exp.is_low(x, k), Exp.is_low(z, k))
    case Nt.Exp.op{_, x, z}:
      Bool.and(Exp.is_low(x, k), Exp.is_low(z, k))
    case Nt.Exp.if{_, x, z, a, b}:
      Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))))

def Exps.are_low(es: List<&2, Nt.Exp>, +k: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.and(Exp.is_low(e, k), Exps.are_low(rest, k))

def Ins.is_low(c: Nt.Ins, +k: Nat) -> Bool:
  match c:
    case Nt.Ins.let{e, d}:
      Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))
    case Nt.Ins.if{_, x, z, h, m}:
      Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))))
    case Nt.Ins.call{_, es, d}:
      Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))
    case Nt.Ins.store{a, _, e, d}:
      Bool.and(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)))
    case Nt.Ins.set{_, e, d}:
      Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))
    case Nt.Ins.flat_get{e, d}:
      Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))
    case Nt.Ins.flat_set{a, e, d}:
      Bool.and(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)))
    case Nt.Ins.jump{_, es}:
      Exps.are_low(es, k)
    case Nt.Ins.goto{e, es}:
      Bool.and(Exp.is_low(e, k), Exps.are_low(es, k))
    case Nt.Ins.ret{e}:
      Exp.is_low(e, k)
    case Nt.Ins.cell{_, es, d}:
      Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))
    case Nt.Ins.fix{_, x, z, a, _, es, d}:
      Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))))
    case Nt.Ins.put{a, x, e, d}:
      Bool.and(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))))
    case Nt.Ins.grow{e, d}:
      Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))
    case Nt.Ins.flat_grow{e, d}:
      Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))
    case Nt.Ins.trap{}:
      True{}

# it is the same with its places in registers
def exp.at(e: Nt.Exp, +y: Rt.Layout, +k: Nat, +ok: {Exp.is_low(e, k) == True{} : Bool}, +hy: High(y, k)) -> {Rl.Exp.at(e, y) == e : Nt.Exp}:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      place.low(a, y, k, ok, hy)
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, ok, hy)) : {Nt.Exp.load{_, i} == Nt.Exp.load{x, i} : Nt.Exp}
      {==}
    case Nt.Exp.field{+k0, +x, +i}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, ok, hy)) : {Nt.Exp.field{k0, _, i} == Nt.Exp.field{k0, x, i} : Nt.Exp}
      {==}
    case Nt.Exp.byte{+x, +z}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.byte{_, Rl.Exp.at(z, y)} == Nt.Exp.byte{x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Rl.Exp.at(z, y), z, exp.at(z, y, k, K.and.r(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.byte{x, _} == Nt.Exp.byte{x, z} : Nt.Exp}
      {==}
    case Nt.Exp.op{+o, +x, +z}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.op{o, _, Rl.Exp.at(z, y)} == Nt.Exp.op{o, x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Rl.Exp.at(z, y), z, exp.at(z, y, k, K.and.r(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.op{o, x, _} == Nt.Exp.op{o, x, z} : Nt.Exp}
      {==}
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok), hy)) : {Nt.Exp.if{o, _, Rl.Exp.at(z, y), Rl.Exp.at(a, y), Rl.Exp.at(b, y)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Rl.Exp.at(z, y), z, exp.at(z, y, k, K.and.l(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok)), hy)) : {Nt.Exp.if{o, x, _, Rl.Exp.at(a, y), Rl.Exp.at(b, y)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Rl.Exp.at(a, y), a, exp.at(a, y, k, K.and.l(Exp.is_low(a, k), Exp.is_low(b, k), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok))), hy)) : {Nt.Exp.if{o, x, z, _, Rl.Exp.at(b, y)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Rl.Exp.at(b, y), b, exp.at(b, y, k, K.and.r(Exp.is_low(a, k), Exp.is_low(b, k), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok))), hy)) : {Nt.Exp.if{o, x, z, a, _} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      {==}

def exps.at(es: List<&2, Nt.Exp>, +y: Rt.Layout, +k: Nat, +ok: {Exps.are_low(es, k) == True{} : Bool}, +hy: High(y, k)) -> {Rl.Exps.at(es, y) == es : List<&2, Nt.Exp>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Exps.are_low(rest, k), ok), hy)) : {Con{_, Rl.Exps.at(rest, y)} == Con{e, rest} : List<&2, Nt.Exp>}
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(rest, y), rest, exps.at(rest, y, k, K.and.r(Exp.is_low(e, k), Exps.are_low(rest, k), ok), hy)) : {Con{e, _} == Con{e, rest} : List<&2, Nt.Exp>}
      {==}

def ins.at(c: Nt.Ins, +y: Rt.Layout, +k: Nat, +ok: {Ins.is_low(c, k) == True{} : Bool}, +hy: High(y, k)) -> {Rl.Ins.at(c, y) == c : Nt.Ins}:
  match c:
    case Nt.Ins.let{+e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.let{_, Rl.Ins.at(d, y)} == Nt.Ins.let{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.let{e, _} == Nt.Ins.let{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.if{+o, +x, +z, +h, +m}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok), hy)) : {Nt.Ins.if{o, _, Rl.Exp.at(z, y), Rl.Ins.at(h, y), Rl.Ins.at(m, y)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(z, y), z, exp.at(z, y, k, K.and.l(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok)), hy)) : {Nt.Ins.if{o, x, _, Rl.Ins.at(h, y), Rl.Ins.at(m, y)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(h, y), h, ins.at(h, y, k, K.and.l(Ins.is_low(h, k), Ins.is_low(m, k), K.and.r(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok))), hy)) : {Nt.Ins.if{o, x, z, _, Rl.Ins.at(m, y)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(m, y), m, ins.at(m, y, k, K.and.r(Ins.is_low(h, k), Ins.is_low(m, k), K.and.r(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok))), hy)) : {Nt.Ins.if{o, x, z, h, _} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      {==}
    case Nt.Ins.call{+u, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(es, y), es, exps.at(es, y, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.call{u, _, Rl.Ins.at(d, y)} == Nt.Ins.call{u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.call{u, es, _} == Nt.Ins.call{u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.store{+a, +i, +e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(a, y), a, exp.at(a, y, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok), hy)) : {Nt.Ins.store{_, i, Rl.Exp.at(e, y), Rl.Ins.at(d, y)} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.store{a, i, _, Rl.Ins.at(d, y)} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.store{a, i, e, _} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.set{+i, +e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.set{i, _, Rl.Ins.at(d, y)} == Nt.Ins.set{i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.set{i, e, _} == Nt.Ins.set{i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_get{+e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_get{_, Rl.Ins.at(d, y)} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_get{e, _} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_set{+a, +e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(a, y), a, exp.at(a, y, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok), hy)) : {Nt.Ins.flat_set{_, Rl.Exp.at(e, y), Rl.Ins.at(d, y)} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.flat_set{a, _, Rl.Ins.at(d, y)} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.flat_set{a, e, _} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.jump{+f, +es}:
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(es, y), es, exps.at(es, y, k, ok, hy)) : {Nt.Ins.jump{f, _} == Nt.Ins.jump{f, es} : Nt.Ins}
      {==}
    case Nt.Ins.goto{+e, +es}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Exps.are_low(es, k), ok), hy)) : {Nt.Ins.goto{_, Rl.Exps.at(es, y)} == Nt.Ins.goto{e, es} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(es, y), es, exps.at(es, y, k, K.and.r(Exp.is_low(e, k), Exps.are_low(es, k), ok), hy)) : {Nt.Ins.goto{e, _} == Nt.Ins.goto{e, es} : Nt.Ins}
      {==}
    case Nt.Ins.ret{+e}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, ok, hy)) : {Nt.Ins.ret{_} == Nt.Ins.ret{e} : Nt.Ins}
      {==}
    case Nt.Ins.cell{+t, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(es, y), es, exps.at(es, y, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.cell{t, _, Rl.Ins.at(d, y)} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.cell{t, es, _} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.fix{+o, +x, +z, +a, +u, +es, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok), hy)) : {Nt.Ins.fix{o, _, Rl.Exp.at(z, y), Rl.Exp.at(a, y), u, Rl.Exps.at(es, y), Rl.Ins.at(d, y)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(z, y), z, exp.at(z, y, k, K.and.l(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)), hy)) : {Nt.Ins.fix{o, x, _, Rl.Exp.at(a, y), u, Rl.Exps.at(es, y), Rl.Ins.at(d, y)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(a, y), a, exp.at(a, y, k, K.and.l(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok))), hy)) : {Nt.Ins.fix{o, x, z, _, u, Rl.Exps.at(es, y), Rl.Ins.at(d, y)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Rl.Exps.at(es, y), es, exps.at(es, y, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)))), hy)) : {Nt.Ins.fix{o, x, z, a, u, _, Rl.Ins.at(d, y)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)))), hy)) : {Nt.Ins.fix{o, x, z, a, u, es, _} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.put{+a, +x, +e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(a, y), a, exp.at(a, y, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok), hy)) : {Nt.Ins.put{_, Rl.Exp.at(x, y), Rl.Exp.at(e, y), Rl.Ins.at(d, y)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(x, y), x, exp.at(x, y, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok)), hy)) : {Nt.Ins.put{a, _, Rl.Exp.at(e, y), Rl.Ins.at(d, y)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok))), hy)) : {Nt.Ins.put{a, x, _, Rl.Ins.at(d, y)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok))), hy)) : {Nt.Ins.put{a, x, e, _} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.grow{+e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.grow{_, Rl.Ins.at(d, y)} == Nt.Ins.grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.grow{e, _} == Nt.Ins.grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_grow{+e, +d}:
      %Equal.sym(Nt.Exp, Rl.Exp.at(e, y), e, exp.at(e, y, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_grow{_, Rl.Ins.at(d, y)} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Rl.Ins.at(d, y), d, ins.at(d, y, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_grow{e, _} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.trap{}:
      {==}

# it is the same with any places
def exp.put(e: Nt.Exp, +y: Rt.Layout, +q: Lr.Places, +k: Nat, +ok: {Exp.is_low(e, k) == True{} : Bool}, +hy: High(y, k)) -> {Lr.Exp.put(e, y, q) == e : Nt.Exp}:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      %Equal.sym(Nat, Lr.Adr.put(a, y, q), a, adr.low(a, y, q, k, ok, hy)) : {Rt.A(_) == Rt.A(a) : Nt.Exp}
      {==}
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, ok, hy)) : {Nt.Exp.load{_, i} == Nt.Exp.load{x, i} : Nt.Exp}
      {==}
    case Nt.Exp.field{+k0, +x, +i}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, ok, hy)) : {Nt.Exp.field{k0, _, i} == Nt.Exp.field{k0, x, i} : Nt.Exp}
      {==}
    case Nt.Exp.byte{+x, +z}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.byte{_, Lr.Exp.put(z, y, q)} == Nt.Exp.byte{x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Lr.Exp.put(z, y, q), z, exp.put(z, y, q, k, K.and.r(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.byte{x, _} == Nt.Exp.byte{x, z} : Nt.Exp}
      {==}
    case Nt.Exp.op{+o, +x, +z}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.op{o, _, Lr.Exp.put(z, y, q)} == Nt.Exp.op{o, x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Lr.Exp.put(z, y, q), z, exp.put(z, y, q, k, K.and.r(Exp.is_low(x, k), Exp.is_low(z, k), ok), hy)) : {Nt.Exp.op{o, x, _} == Nt.Exp.op{o, x, z} : Nt.Exp}
      {==}
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok), hy)) : {Nt.Exp.if{o, _, Lr.Exp.put(z, y, q), Lr.Exp.put(a, y, q), Lr.Exp.put(b, y, q)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Lr.Exp.put(z, y, q), z, exp.put(z, y, q, k, K.and.l(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok)), hy)) : {Nt.Exp.if{o, x, _, Lr.Exp.put(a, y, q), Lr.Exp.put(b, y, q)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Lr.Exp.put(a, y, q), a, exp.put(a, y, q, k, K.and.l(Exp.is_low(a, k), Exp.is_low(b, k), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok))), hy)) : {Nt.Exp.if{o, x, z, _, Lr.Exp.put(b, y, q)} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Lr.Exp.put(b, y, q), b, exp.put(b, y, q, k, K.and.r(Exp.is_low(a, k), Exp.is_low(b, k), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Exp.is_low(b, k))), ok))), hy)) : {Nt.Exp.if{o, x, z, a, _} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      {==}

def exps.put(es: List<&2, Nt.Exp>, +y: Rt.Layout, +q: Lr.Places, +k: Nat, +ok: {Exps.are_low(es, k) == True{} : Bool}, +hy: High(y, k)) -> {Lr.Exps.put(es, y, q) == es : List<&2, Nt.Exp>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Exps.are_low(rest, k), ok), hy)) : {Con{_, Lr.Exps.put(rest, y, q)} == Con{e, rest} : List<&2, Nt.Exp>}
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(rest, y, q), rest, exps.put(rest, y, q, k, K.and.r(Exp.is_low(e, k), Exps.are_low(rest, k), ok), hy)) : {Con{e, _} == Con{e, rest} : List<&2, Nt.Exp>}
      {==}

def ins.put(c: Nt.Ins, +y: Rt.Layout, +q: Lr.Places, +k: Nat, +ok: {Ins.is_low(c, k) == True{} : Bool}, +hy: High(y, k)) -> {Lr.Ins.put(c, y, q) == c : Nt.Ins}:
  match c:
    case Nt.Ins.let{+e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.let{_, Lr.Ins.put(d, y, q)} == Nt.Ins.let{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.let{e, _} == Nt.Ins.let{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.if{+o, +x, +z, +h, +m}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok), hy)) : {Nt.Ins.if{o, _, Lr.Exp.put(z, y, q), Lr.Ins.put(h, y, q), Lr.Ins.put(m, y, q)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(z, y, q), z, exp.put(z, y, q, k, K.and.l(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok)), hy)) : {Nt.Ins.if{o, x, _, Lr.Ins.put(h, y, q), Lr.Ins.put(m, y, q)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(h, y, q), h, ins.put(h, y, q, k, K.and.l(Ins.is_low(h, k), Ins.is_low(m, k), K.and.r(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok))), hy)) : {Nt.Ins.if{o, x, z, _, Lr.Ins.put(m, y, q)} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(m, y, q), m, ins.put(m, y, q, k, K.and.r(Ins.is_low(h, k), Ins.is_low(m, k), K.and.r(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k)), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Ins.is_low(h, k), Ins.is_low(m, k))), ok))), hy)) : {Nt.Ins.if{o, x, z, h, _} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      {==}
    case Nt.Ins.call{+u, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(es, y, q), es, exps.put(es, y, q, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.call{u, _, Lr.Ins.put(d, y, q)} == Nt.Ins.call{u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.call{u, es, _} == Nt.Ins.call{u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.store{+a, +i, +e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(a, y, q), a, exp.put(a, y, q, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok), hy)) : {Nt.Ins.store{_, i, Lr.Exp.put(e, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.store{a, i, _, Lr.Ins.put(d, y, q)} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.store{a, i, e, _} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.set{+i, +e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.set{i, _, Lr.Ins.put(d, y, q)} == Nt.Ins.set{i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.set{i, e, _} == Nt.Ins.set{i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_get{+e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_get{_, Lr.Ins.put(d, y, q)} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_get{e, _} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_set{+a, +e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(a, y, q), a, exp.put(a, y, q, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok), hy)) : {Nt.Ins.flat_set{_, Lr.Exp.put(e, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.flat_set{a, _, Lr.Ins.put(d, y, q)} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), ok)), hy)) : {Nt.Ins.flat_set{a, e, _} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.jump{+f, +es}:
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(es, y, q), es, exps.put(es, y, q, k, ok, hy)) : {Nt.Ins.jump{f, _} == Nt.Ins.jump{f, es} : Nt.Ins}
      {==}
    case Nt.Ins.goto{+e, +es}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Exps.are_low(es, k), ok), hy)) : {Nt.Ins.goto{_, Lr.Exps.put(es, y, q)} == Nt.Ins.goto{e, es} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(es, y, q), es, exps.put(es, y, q, k, K.and.r(Exp.is_low(e, k), Exps.are_low(es, k), ok), hy)) : {Nt.Ins.goto{e, _} == Nt.Ins.goto{e, es} : Nt.Ins}
      {==}
    case Nt.Ins.ret{+e}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, ok, hy)) : {Nt.Ins.ret{_} == Nt.Ins.ret{e} : Nt.Ins}
      {==}
    case Nt.Ins.cell{+t, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(es, y, q), es, exps.put(es, y, q, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.cell{t, _, Lr.Ins.put(d, y, q)} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.cell{t, es, _} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.fix{+o, +x, +z, +a, +u, +es, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok), hy)) : {Nt.Ins.fix{o, _, Lr.Exp.put(z, y, q), Lr.Exp.put(a, y, q), u, Lr.Exps.put(es, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(z, y, q), z, exp.put(z, y, q, k, K.and.l(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)), hy)) : {Nt.Ins.fix{o, x, _, Lr.Exp.put(a, y, q), u, Lr.Exps.put(es, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(a, y, q), a, exp.put(a, y, q, k, K.and.l(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok))), hy)) : {Nt.Ins.fix{o, x, z, _, u, Lr.Exps.put(es, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Lr.Exps.put(es, y, q), es, exps.put(es, y, q, k, K.and.l(Exps.are_low(es, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)))), hy)) : {Nt.Ins.fix{o, x, z, a, u, _, Lr.Ins.put(d, y, q)} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exps.are_low(es, k), Ins.is_low(d, k), K.and.r(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k))), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(z, k), Bool.and(Exp.is_low(a, k), Bool.and(Exps.are_low(es, k), Ins.is_low(d, k)))), ok)))), hy)) : {Nt.Ins.fix{o, x, z, a, u, es, _} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.put{+a, +x, +e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(a, y, q), a, exp.put(a, y, q, k, K.and.l(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok), hy)) : {Nt.Ins.put{_, Lr.Exp.put(x, y, q), Lr.Exp.put(e, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(x, y, q), x, exp.put(x, y, q, k, K.and.l(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok)), hy)) : {Nt.Ins.put{a, _, Lr.Exp.put(e, y, q), Lr.Ins.put(d, y, q)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok))), hy)) : {Nt.Ins.put{a, x, _, Lr.Ins.put(d, y, q)} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), K.and.r(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k)), K.and.r(Exp.is_low(a, k), Bool.and(Exp.is_low(x, k), Bool.and(Exp.is_low(e, k), Ins.is_low(d, k))), ok))), hy)) : {Nt.Ins.put{a, x, e, _} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.grow{+e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.grow{_, Lr.Ins.put(d, y, q)} == Nt.Ins.grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.grow{e, _} == Nt.Ins.grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_grow{+e, +d}:
      %Equal.sym(Nt.Exp, Lr.Exp.put(e, y, q), e, exp.put(e, y, q, k, K.and.l(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_grow{_, Lr.Ins.put(d, y, q)} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Lr.Ins.put(d, y, q), d, ins.put(d, y, q, k, K.and.r(Exp.is_low(e, k), Ins.is_low(d, k), ok), hy)) : {Nt.Ins.flat_grow{e, _} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.trap{}:
      {==}

def lim.up(+s: Nat, +n: Nat, +x: Nat, +le: Sp.Le(x, n)) -> Sp.Le(s, Nat.sub(Nat.add(s, n), x)):
  L.le.less(x, s, Nat.sub(Nat.add(s, n), x), (%Equal.sym(Nat, Nat.add(x, Nat.sub(Nat.add(s, n), x)), Nat.add(s, n), K.le.sub(x, Nat.add(s, n), K.le.trans(x, n, Nat.add(s, n), le, L.le.up(s, n)))) : Sp.Le(Nat.add(x, s), _);
    L.lin([x, s, n], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (le, Unit{}), {==}) : Sp.Le(Nat.add(x, s), Nat.add(x, Nat.sub(Nat.add(s, n), x)))))

# The places of a layout are past the address 9, which is past all of those
def fine.high(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> High(y, 9n):
  (+st, (_, (+sn, _))) = fine
  +s = Rt.Layout.start(y)
  +hs = K.le.trans(9n, 32n, s, {==}, st)
  +lo = {K.le.add(s, Rt.Layout.nursery(y)) : Sp.Le(s, Rt.Layout.old(y))}
  (hs, (K.le.trans(9n, s, Rt.Layout.lim(y), hs, lim.up(s, Rt.Layout.nursery(y), Rt.Layout.spare(y), sn)), K.le.trans(9n, s, Rt.Layout.old(y), hs, lo)))
