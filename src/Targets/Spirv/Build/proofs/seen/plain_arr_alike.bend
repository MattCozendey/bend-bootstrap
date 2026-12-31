# arr_alike.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_alike.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Prims/proofs/kit.bend as Pk

def Goes(+own9: Ow.Own, +h: Nt.Ins, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  @+o: Nt.Res -> D0.Does(own9, h, q, ls, s, fs, o) -> D0.Does(own9, c, q, ls, s, fs, o)

def label.test(+own9: Ow.Own, s: Nt.State, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Sd.Name.is_eq(k, k2) == x : Bool},
  +hi: Me0.Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Me0.Has(ls, j, A.Sh{k2, r2, d2}, b2, o2)) -> {Gv9.State.test(own9, s, Nt.Test.same{}, Me0.Label(i), Me0.Label(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.same{}, Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, i), n), Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, j), n)) == Some{_} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, o}}, Me0.has.ptr(ls, i, k, r, d, b, o, hi)) : {Nt.Exp.test.run(Nt.Test.same{}, Nt.Exp.op.run(Nt.Op.label{}, _, n), Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, j), n)) == Some{Sd.Name.is_eq(k, k2)} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.ptr{Nt.Cell.ctor{k2, r2}, d2, b2, o2}}, Me0.has.ptr(ls, j, k2, r2, d2, b2, o2, hj)) : {Nt.Exp.test.run(Nt.Test.same{}, Some{Nt.Wd.lab{k}}, Nt.Exp.op.run(Nt.Op.label{}, _, n)) == Some{Sd.Name.is_eq(k, k2)} : Maybe<&2, Bool>}
      {==}

def width.test(+own9: Ow.Own, s: Nt.State, +i: Nat, +j: Nat, +t: A.Sh, +b: Nat, +o: Bool, +u: A.Sh, +c: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Nat.is_eq(A.Sh.r(t), A.Sh.r(u)) == x : Bool}, +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fu: {Nt.Nat.fits(A.Sh.r(u)) == True{} : Bool},
  +hi: Me0.Has(ls, i, t, b, o), +hj: Me0.Has(ls, j, u, c, o2)) -> {Gv9.State.test(own9, s, Nt.Test.eq{}, Me0.Width(i), Me0.Width(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, i)), Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, j))) == Some{_} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, i)), Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, j)), Nt.Wd.num{A.Sh.r(t)}, Nt.Wd.num{A.Sh.r(u)}, Some{Nat.is_eq(A.Sh.r(t), A.Sh.r(u))},
        Ao.op.at(Nt.Op.size{}, n, Nt.Wds.get(ls, i), Nt.Wd.none{}, A.Sh.word(t, b, o), Some{Nt.Wd.num{A.Sh.r(t)}}, {==}, hi, Me0.sh.size(t, b, o, ft)), Ao.op.at(Nt.Op.size{}, n, Nt.Wds.get(ls, j), Nt.Wd.none{}, A.Sh.word(u, c, o2), Some{Nt.Wd.num{A.Sh.r(u)}}, {==}, hj, Me0.sh.size(u, c, o2, fu)), {==})

def flag.test(+own9: Ow.Own, s: Nt.State, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Nat.is_eq(Me0.Bit(d), Me0.Bit(d2)) == x : Bool},
  +hi: Me0.Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Me0.Has(ls, j, A.Sh{k2, r2, d2}, b2, o2)) -> {Gv9.State.test(own9, s, Nt.Test.eq{}, Me0.Flag(i), Me0.Flag(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      +y = {Some{Nt.Wd.num{1n}} : Maybe<&2, Nt.Wd>}
      +z = {Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, i), n), y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, j), n), y, z)) == Some{_} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, o}}, Me0.has.ptr(ls, i, k, r, d, b, o, hi)) :
        {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, _, n), y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, j), n), y, z)) == Some{Nat.is_eq(Me0.Bit(d), Me0.Bit(d2))} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.ptr{Nt.Cell.ctor{k2, r2}, d2, b2, o2}}, Me0.has.ptr(ls, j, k2, r2, d2, b2, o2, hj)) :
        {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Some{d}, y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, _, n), y, z)) == Some{Nat.is_eq(Me0.Bit(d), Me0.Bit(d2))} : Maybe<&2, Bool>}
      Me0.bits(d, d2)

def alike.go(+own9: Ow.Own, -G: Type, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +hi: Me0.Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Me0.Has(ls, j, A.Sh{k2, r2, d2}, b2, o2),
  +ft: {Nt.Nat.fits(r) == True{} : Bool}, +fu: {Nt.Nat.fits(r2) == True{} : Bool}, x: Ae.Known(Sd.Name.is_eq(k, k2)), y: Ae.Known(Nat.is_eq(r, r2)), z: Ae.Known(Nat.is_eq(Me0.Bit(d), Me0.Bit(d2))),
  yes: {A.Sh{k, r, d} == A.Sh{k2, r2, d2} : A.Sh} -> Goes(own9, h, Me0.If(i, j, h, m), q, ls, s, fs) -> G, no: Goes(own9, m, Me0.If(i, j, h, m), q, ls, s, fs) -> G) -> G:
  match x y z:
    case Inr{+e} _ _:
      no(+x0 => g => Inr{(label.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, False{}, e, hi, hj), g)})
    case Inl{+e} Inr{+f} _:
      no(+x0 => g => Inl{(label.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj), Inr{(width.test(own9, s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, False{}, f, ft, fu, hi, hj), g)})})
    case Inl{+e} Inl{+f} Inr{+c}:
      no(+x0 => g => Inl{(label.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj), Inl{(width.test(own9, s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, True{}, f, ft, fu, hi, hj),
        Inr{(flag.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, False{}, c, hi, hj), g)})})})
    case Inl{+e} Inl{+f} Inl{+c}:
      yes(Me0.sh.eq(k, r, d, k2, r2, d2, Pk.name.eq(k, k2, e), K.eq.nat(r, r2, f), Me0.bit.inj(d, d2, c)), +x0 => g => Inl{(label.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj),
        Inl{(width.test(own9, s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, True{}, f, ft, fu, hi, hj), Inl{(flag.test(own9, s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, c, hi, hj), g)})})})

def alike.run(+own9: Ow.Own, -G: Type, +i: Nat, +j: Nat, t: A.Sh, +b: Nat, +o: Bool, u: A.Sh, +c: Nat, +o2: Bool, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +hi: Me0.Has(ls, i, t, b, o), +hj: Me0.Has(ls, j, u, c, o2),
  +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fu: {Nt.Nat.fits(A.Sh.r(u)) == True{} : Bool}, yes: {t == u : A.Sh} -> Goes(own9, h, Me0.If(i, j, h, m), q, ls, s, fs) -> G, no: Goes(own9, m, Me0.If(i, j, h, m), q, ls, s, fs) -> G) -> G:
  match t u:
    case A.Sh{+k, +r, +d} A.Sh{+k2, +r2, +d2}:
      alike.go(own9, G, i, j, k, r, d, b, o, k2, r2, d2, c, o2, h, m, q, ls, s, fs, hi, hj, ft, fu, Ae.known(Sd.Name.is_eq(k, k2)), Ae.known(Nat.is_eq(r, r2)), Ae.known(Nat.is_eq(Me0.Bit(d), Me0.Bit(d2))), yes, no)
