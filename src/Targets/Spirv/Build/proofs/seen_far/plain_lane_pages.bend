# lane_pages.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_pages.bend as Me0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/bulk_pages.bend as Bp

def pick.mono(+own9: Gv9.Wide, -A: Data, b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, h: Me0.Mono(A, x, y)) -> Me0.Mono(A, Bool.pick(Maybe<&2, A>, b, x, None{}), Bool.pick(Maybe<&2, A>, b, y, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.next(+own9: Gv9.Wide, b: Bool, -x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, -q: Nat, -p: Nat, h: Me0.Next.maybe(x, y, q, p)) -> Me0.Next.maybe(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), Bool.pick(Maybe<&2, Nt.State>, b, y, None{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.made(+own9: Gv9.Wide, b: Bool, -x: Nt.Made, -y: Nt.Made, -q: Nat, -p: Nat, h: Me0.Next.made(x, y, q, p)) -> Me0.Next.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, b, y, Nt.Made.wrong{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def next.paged(+own9: Gv9.Wide, s: Nt.State, +q: Nat) -> {Gv9.State.next(Me0.State.paged(s, q)) == Gv9.State.next(s) : Nat}:
  match s:
    case Nt.State{_, Nil{}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.adr{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.ptr{_, _, _, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.ctor{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.odd{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.lab{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.rfl{}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.opq{}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.nil{}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.nat{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.word{_, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.u32{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.fun{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.exp{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.none{}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.hdr{_, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.fwd{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.num{_}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.arr{_, _, _, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.flat{_, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.slot{_, _}, _}, _, _, _}:
      {==}
    case Nt.State{_, Con{Nt.Wd.raw{_}, _}, _, _, _}:
      {==}

def load(+own9: Gv9.Wide, +m: Me0.Words(), +w: Nt.Wd, +i: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Me0.Mono(Nt.Wd, Gv9.Mem.load(own9, m, q, w, i), Gv9.Mem.load(own9, m, p, w, i)):
  pick.mono(own9, Nt.Wd, Ck.Ok(Gv9.rule(own9), Ck.Adr(w, i)), Nt.Mem.load(m, q, w, i), Nt.Mem.load(m, p, w, i), Me0.load(m, w, i, p, q, le))

def field.if(+own9: Gv9.Wide, b: Bool, +m: Me0.Words(), w: Nt.Wd, +i: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Me0.Mono(Nt.Wd, Gv9.Exp.field.if(own9, b, m, q, w, i), Gv9.Exp.field.if(own9, b, m, p, w, i)):
  match b w:
    case False{} _:
      Unit{}
    case True{} Nt.Wd.ptr{+x0, +x1, +x2, +x3}:
      load(own9, m, Nt.Wd.ptr{x0, x1, x2, x3}, i, p, q, le)
    case True{} Nt.Wd.ctor{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.ctor{x0}, i))
    case True{} Nt.Wd.odd{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.odd{x0}, i))
    case True{} Nt.Wd.lab{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.lab{x0}, i))
    case True{} Nt.Wd.rfl{}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.rfl{}, i))
    case True{} Nt.Wd.opq{}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.opq{}, i))
    case True{} Nt.Wd.nil{}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.nil{}, i))
    case True{} Nt.Wd.nat{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.nat{x0}, i))
    case True{} Nt.Wd.word{+x0, +x1}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.word{x0, x1}, i))
    case True{} Nt.Wd.u32{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.u32{x0}, i))
    case True{} Nt.Wd.fun{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.fun{x0}, i))
    case True{} Nt.Wd.exp{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.exp{x0}, i))
    case True{} Nt.Wd.none{}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.none{}, i))
    case True{} Nt.Wd.hdr{+x0, +x1}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.hdr{x0, x1}, i))
    case True{} Nt.Wd.fwd{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.fwd{x0}, i))
    case True{} Nt.Wd.adr{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.adr{x0}, i))
    case True{} Nt.Wd.num{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.num{x0}, i))
    case True{} Nt.Wd.arr{+x0, +x1, +x2, +x3}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.arr{x0, x1, x2, x3}, i))
    case True{} Nt.Wd.flat{+x0, +x1}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.flat{x0, x1}, i))
    case True{} Nt.Wd.slot{+x0, +x1}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.slot{x0, x1}, i))
    case True{} Nt.Wd.raw{+x0}:
      Me0.mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.raw{x0}, i))

def byte.mono(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), pl: Nt.Place) -> Me0.Mono(Nt.Wd, Gv9.Mem.byte(own9, m, q, pl), Gv9.Mem.byte(own9, m, p, pl)):
  match pl:
    case Nt.Place{+a, +i}:
      Me0.mono.map(Nt.Wd, Nt.Wd, Gv9.Mem.load(own9, m, q, Nt.Wd.adr{a}, 0n), Gv9.Mem.load(own9, m, p, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), load(own9, m, Nt.Wd.adr{a}, 0n, p, q, le), +x => Me0.mono.refl(Nt.Wd, Nt.Raw.get(Some{x}, i)), Unit{})

def load.run(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +i: Nat, +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, n: Me0.Mono(Nt.Wd, a, b)) -> Me0.Mono(Nt.Wd, Gv9.Exp.load.run(own9, m, q, a, i), Gv9.Exp.load.run(own9, m, p, b, i)):
  match b n:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Me0.Mono(Nt.Wd, Gv9.Exp.load.run(own9, m, q, _, i), Gv9.Mem.load(own9, m, p, x, i))
      load(own9, m, x, i, p, q, le)
    case None{} _:
      Unit{}

def field.run(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +k: List<&2, Word(8n)>, +i: Nat, +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, n: Me0.Mono(Nt.Wd, a, b)) -> Me0.Mono(Nt.Wd, Gv9.Exp.field.run(own9, m, q, k, a, i), Gv9.Exp.field.run(own9, m, p, k, b, i)):
  match b n:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Me0.Mono(Nt.Wd, Gv9.Exp.field.run(own9, m, q, k, _, i), Gv9.Exp.field.run(own9, m, p, k, Some{x}, i))
      field.if(own9, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, x, i, p, q, le)
    case None{} _:
      Unit{}

def byte.num(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +b: Nat, y: Nt.Wd) -> Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, Some{Nt.Wd.adr{b}}, Some{y}), Gv9.Exp.byte.run(own9, m, p, Some{Nt.Wd.adr{b}}, Some{y})):
  match y:
    case Nt.Wd.num{+n}:
      byte.mono(own9, m, p, q, le, Nt.Place.of(n, b))
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def byte.adr(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), x: Nt.Wd, +y: Nt.Wd) -> Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, Some{x}, Some{y}), Gv9.Exp.byte.run(own9, m, p, Some{x}, Some{y})):
  match x:
    case Nt.Wd.adr{+b}:
      byte.num(own9, m, p, q, le, b, y)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def byte.half(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, x: Nt.Wd) -> {Gv9.Exp.byte.run(own9, m, p, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.run(+own9: Gv9.Wide, +m: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, +c: Maybe<&2, Nt.Wd>, d: Maybe<&2, Nt.Wd>, n: Me0.Mono(Nt.Wd, a, b), o: Me0.Mono(Nt.Wd, c, d)) -> Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, a, c), Gv9.Exp.byte.run(own9, m, p, b, d)):
  match b d n o:
    case Some{+x} Some{+y} e f:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, _, c), Gv9.Exp.byte.run(own9, m, p, Some{x}, Some{y}))
      %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{y}, f) : Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, Some{x}, _), Gv9.Exp.byte.run(own9, m, p, Some{x}, Some{y}))
      byte.adr(own9, m, p, q, le, x, y)
    case Some{+x} None{} _ _:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Exp.byte.run(own9, m, p, Some{x}, None{}), None{}, byte.half(own9, m, p, x)) : Me0.Mono(Nt.Wd, Gv9.Exp.byte.run(own9, m, q, a, c), _)
      Unit{}
    case None{} _ _ _:
      Unit{}

def exp(+own9: Gv9.Wide, e: Nt.Exp, +ls: Me0.Words(), +m: Me0.Words(), +gs: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Me0.Mono(Nt.Wd, Gv9.Exp.run(own9, e, ls, m, gs, q), Gv9.Exp.run(own9, e, ls, m, gs, p)):
  match e:
    case Nt.Exp.loc{+i}:
      Me0.mono.refl(Nt.Wd, Nt.Wds.get(ls, i))
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{+i}:
      Me0.mono.refl(Nt.Wd, Nt.Wds.get(gs, i))
    case Nt.Exp.load{+x, +i}:
      load.run(own9, m, p, q, le, i, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, x, ls, m, gs, p), exp(own9, x, ls, m, gs, p, q, le))
    case Nt.Exp.field{+k, +x, +i}:
      field.run(own9, m, p, q, le, k, i, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, x, ls, m, gs, p), exp(own9, x, ls, m, gs, p, q, le))
    case Nt.Exp.byte{+x, +z}:
      byte.run(own9, m, p, q, le, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, x, ls, m, gs, p), Gv9.Exp.run(own9, z, ls, m, gs, q), Gv9.Exp.run(own9, z, ls, m, gs, p), exp(own9, x, ls, m, gs, p, q, le), exp(own9, z, ls, m, gs, p, q, le))
    case Nt.Exp.op{+o, +x, +z}:
      Me0.two(Nt.Wd, Nt.Wd, Nt.Wd, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, x, ls, m, gs, p), Gv9.Exp.run(own9, z, ls, m, gs, q), Gv9.Exp.run(own9, z, ls, m, gs, p), u => v => Nt.Exp.op.run(o, u, v), exp(own9, x, ls, m, gs, p, q, le), exp(own9, z, ls, m, gs, p, q, le),
        u => Me0.op.none(o, u), +u => {==}, +u => +v => Me0.mono.refl(Nt.Wd, Nt.Op.run(o, u, v)))
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      Me0.if.mono(Nt.Exp.test.run(o, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, z, ls, m, gs, q)), Nt.Exp.test.run(o, Gv9.Exp.run(own9, x, ls, m, gs, p), Gv9.Exp.run(own9, z, ls, m, gs, p)), Gv9.Exp.run(own9, a, ls, m, gs, q), Gv9.Exp.run(own9, a, ls, m, gs, p), Gv9.Exp.run(own9, b, ls, m, gs, q), Gv9.Exp.run(own9, b, ls, m, gs, p),
        Me0.test.mono(o, Gv9.Exp.run(own9, x, ls, m, gs, q), Gv9.Exp.run(own9, x, ls, m, gs, p), Gv9.Exp.run(own9, z, ls, m, gs, q), Gv9.Exp.run(own9, z, ls, m, gs, p), exp(own9, x, ls, m, gs, p, q, le), exp(own9, z, ls, m, gs, p, q, le)), exp(own9, a, ls, m, gs, p, q, le), exp(own9, b, ls, m, gs, p, q, le))

def exps(+own9: Gv9.Wide, es: List<&2, Nt.Exp>, +ls: Me0.Words(), +m: Me0.Words(), +gs: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Me0.Mono(Me0.Words(), Gv9.Exp.runs(own9, es, ls, m, gs, q), Gv9.Exp.runs(own9, es, ls, m, gs, p)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Me0.two(Nt.Wd, Me0.Words(), Me0.Words(), Gv9.Exp.run(own9, e, ls, m, gs, q), Gv9.Exp.run(own9, e, ls, m, gs, p), Gv9.Exp.runs(own9, rest, ls, m, gs, q), Gv9.Exp.runs(own9, rest, ls, m, gs, p), u => v => Nt.Wds.cons(u, v), exp(own9, e, ls, m, gs, p, q, le), exps(own9, rest, ls, m, gs, p, q, le), u => Me0.cons.none(u), +u => {==}, +u => +v => {==})

def expr(+own9: Gv9.Wide, +e: Nt.Exp, +ls: Me0.Words(), s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Mono(Nt.Wd, Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls)):
  match s f:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{x, _}:
      exp(own9, e, ls, m, gs, pages, q, Me0.more(pages, p, q, x, le))

def exprs(+own9: Gv9.Wide, +es: List<&2, Nt.Exp>, +ls: Me0.Words(), s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Mono(Me0.Words(), Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls)):
  match s f:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{x, _}:
      exps(own9, es, ls, m, gs, pages, q, Me0.more(pages, p, q, x, le))

def tests(+own9: Gv9.Wide, +o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +ls: Me0.Words(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +f: Me0.Full(s, p)) -> Me0.Mono(Bool, Gv9.State.test(own9, Me0.State.paged(s, q), o, x, z, ls), Gv9.State.test(own9, s, o, x, z, ls)):
  Me0.test.mono(o, Gv9.State.exp(own9, Me0.State.paged(s, q), x, ls), Gv9.State.exp(own9, s, x, ls), Gv9.State.exp(own9, Me0.State.paged(s, q), z, ls), Gv9.State.exp(own9, s, z, ls), expr(own9, x, ls, s, p, q, le, f), expr(own9, z, ls, s, p, q, le, f))

def store.next(+own9: Gv9.Wide, +s: Nt.State, +a: Nat, +w: Nt.Wd, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Next.maybe(Gv9.State.store(own9, Me0.State.paged(s, q), a, w), Gv9.State.store(own9, s, a, w), q, p):
  pick.next(own9, Ck.Put.ok(Gv9.rule(own9), a), Nt.State.store(Me0.State.paged(s, q), a, w), Nt.State.store(s, a, w), q, p, Me0.store.next(s, a, w, p, q, le, f))

def put.of(+own9: Gv9.Wide, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Next.maybe(Gv9.State.put.of(own9, w, Me0.State.paged(s, q), a), Gv9.State.put.of(own9, w, s, a), q, p):
  match w:
    case Some{+x}:
      pick.next(own9, Ck.Byte.ok(Gv9.rule(own9), a), Nt.State.store(Me0.State.paged(s, q), a, x), Nt.State.store(s, a, x), q, p, Me0.store.next(s, a, x, p, q, le, f))
    case None{}:
      Unit{}

def put.next(+own9: Gv9.Wide, s: Nt.State, pl: Nt.Place, +b: Word(8n), +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Next.maybe(Gv9.State.put(own9, Me0.State.paged(s, q), pl, b), Gv9.State.put(own9, s, pl, b), q, p):
  match s pl f:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.Place{+a, +i} f0:
      put.of(own9, Nt.Raw.put(i, Nt.Mem.get(m, a), b), Nt.State{m, gs, pages, max, oks}, a, p, q, le, f0)

def cell.next(+own9: Gv9.Wide, +s: Nt.State, +t: Nt.Cell, +ws: Me0.Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Me0.Full(s, p)) -> Me0.Next.made(Gv9.State.cell(own9, Me0.State.paged(s, q), t, ws), Gv9.State.cell(own9, s, t, ws), q, p):
  %Equal.sym(Nat, Gv9.State.next(Me0.State.paged(s, q)), Gv9.State.next(s), next.paged(own9, s, q)) : Me0.Next.made(Bool.pick(Nt.Made, Ck.Cell.ok(Gv9.rule(own9), t, _, List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.paged(s, q), t, ws), Nt.Made.wrong{}), Gv9.State.cell(own9, s, t, ws), q, p)
  pick.made(own9, Ck.Cell.ok(Gv9.rule(own9), t, Gv9.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.paged(s, q), t, ws), Nt.State.cell(s, t, ws), q, p, Me0.cell.next(s, t, ws, p, q, le, f))

def imm(+own9: Gv9.Wide, s: Nt.State, +w: Nt.Wd, +ls: Me0.Words()) -> {Gv9.State.exp(own9, s, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def grows(+own9: Gv9.Wide, +e: Nt.Exp, +ls: Me0.Words(), +s: Nt.State, +d: Nt.Ins, -f: Nt.Ins -> Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Ins -> Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Me0.Full(s, p), c: Me0.Some.pages(e), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Me0.Full(t, p) -> Me0.Wide(f(d, w, Me0.State.paged(t, q)), g(d, w, t), q, p)) ->
  Me0.Wide(Nt.Res.num(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), k => Nt.Res.made(Nt.State.grow(Me0.State.paged(s, q), k), f(d))), Nt.Res.num(Gv9.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p):
  (+n, (+e0, +some)) = c
  %Equal.sym(Nt.Exp, e, Nt.Exp.imm{Nt.Wd.num{n}}, e0) : Me0.Wide(Nt.Res.num(Gv9.State.exp(own9, Me0.State.paged(s, q), _, ls), k => Nt.Res.made(Nt.State.grow(Me0.State.paged(s, q), k), f(d))), Nt.Res.num(Gv9.State.exp(own9, s, _, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Me0.State.paged(s, q), Nt.Exp.imm{Nt.Wd.num{n}}, ls), Some{Nt.Wd.num{n}}, imm(own9, Me0.State.paged(s, q), Nt.Wd.num{n}, ls)) :
    Me0.Wide(Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(Me0.State.paged(s, q), k), f(d))), Nt.Res.num(Gv9.State.exp(own9, s, Nt.Exp.imm{Nt.Wd.num{n}}, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, s, Nt.Exp.imm{Nt.Wd.num{n}}, ls), Some{Nt.Wd.num{n}}, imm(own9, s, Nt.Wd.num{n}, ls)) :
    Me0.Wide(Nt.Res.made(Nt.State.grow(Me0.State.paged(s, q), n), f(d)), Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  Me0.made(Nt.State.grow(Me0.State.paged(s, q), n), Nt.State.grow(s, n), f(d), g(d), q, p, Me0.grow.next(s, n, some, p, q, le, l), h)

def set.run(+own9: Gv9.Wide, +n: Nat, +d: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +i: Nat, +w: Nt.Wd, +p: Nat, +q: Nat, h: Sp.And({Nt.State.set(Me0.State.paged(s, q), i, w) == Me0.State.paged(Nt.State.set(s, i, w), q) : Nt.State}, Me0.Full(Nt.State.set(s, i, w), p)),
  g: @+l: Me0.Full(Nt.State.set(s, i, w), p) -> Me0.Wide(Gv9.Ins.run(own9, n, d, ls, Me0.State.paged(Nt.State.set(s, i, w), q), fs), Gv9.Ins.run(own9, n, d, ls, Nt.State.set(s, i, w), fs), q, p)) -> Me0.Wide(Gv9.Ins.run(own9, n, d, ls, Nt.State.set(Me0.State.paged(s, q), i, w), fs), Gv9.Ins.run(own9, n, d, ls, Nt.State.set(s, i, w), fs), q, p):
  (e, +l) = h
  %Equal.sym(Nt.State, Nt.State.set(Me0.State.paged(s, q), i, w), Me0.State.paged(Nt.State.set(s, i, w), q), e) : Me0.Wide(Gv9.Ins.run(own9, n, d, ls, _, fs), Gv9.Ins.run(own9, n, d, ls, Nt.State.set(s, i, w), fs), q, p)
  g(l)

def flat.get.run(+own9: Gv9.Wide, +n0: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, e0: {Nt.State.flat(Me0.State.paged(s, q)) == Nt.State.flat(s) : Nt.Wd}, h: Me0.Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p)) -> Me0.Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(Me0.State.paged(s, q)), Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p):
  %Equal.sym(Nt.Wd, Nt.State.flat(Me0.State.paged(s, q)), Nt.State.flat(s), e0) : Me0.Wide(Nt.Res.word(Nt.Flat.get(_, Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p)
  h

def flat.set.run(+own9: Gv9.Wide, +n0: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, e0: {Nt.State.flat(Me0.State.paged(s, q)) == Nt.State.flat(s) : Nt.Wd}, h: Me0.Wide(Nt.Res.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Me0.State.paged(s, q)), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q, p)) -> Me0.Wide(Nt.Res.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(Me0.State.paged(s, q)), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Me0.State.paged(s, q)), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q, p):
  %Equal.sym(Nt.Wd, Nt.State.flat(Me0.State.paged(s, q)), Nt.State.flat(s), e0) : Me0.Wide(Nt.Res.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(_, Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Me0.State.paged(s, q)), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q, p)
  h

def run(+own9: Gv9.Wide, n: Nat, c: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +all: Me0.All(fs), ok: Me0.Grows(c), +l: Me0.Full(s, p)) -> Me0.Wide(Gv9.Ins.run(own9, n, c, ls, Me0.State.paged(s, q), fs), Gv9.Ins.run(own9, n, c, ls, s, fs), q, p):
  match n c ok:
    case +n0 Nt.Ins.let{+e, +d} +k:
      Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), q, p, expr(own9, e, ls, s, p, q, le, l), +w => run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +m} Tuple{+k1, +k2}:
      Me0.when(Gv9.State.test(own9, Me0.State.paged(s, q), o, x, y, ls), Gv9.State.test(own9, s, o, x, y, ls), u => Gv9.Ins.run(own9, n0, h, ls, Me0.State.paged(s, q), fs), u => Gv9.Ins.run(own9, n0, m, ls, Me0.State.paged(s, q), fs), u => Gv9.Ins.run(own9, n0, h, ls, s, fs), u => Gv9.Ins.run(own9, n0, m, ls, s, fs), q, p, tests(own9, o, x, y, ls, s, p, q, le, l), u => run(own9, n0, h, ls, s, fs, p, q, le, all, k1, l), u => run(own9, n0, m, ls, s, fs, p, q, le, all, k2, l))
    case +n0 Nt.Ins.cell{+t, +es, +d} +k:
      Me0.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.made(Gv9.State.cell(own9, Me0.State.paged(s, q), t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, exprs(own9, es, ls, s, p, q, le, l), +ws => Me0.made(Gv9.State.cell(own9, Me0.State.paged(s, q), t, ws), Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, cell.next(own9, s, t, ws, p, q, le, l), +w => +s2 => +l2 => run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d} +k:
      Me0.adr(Nt.Wd.plus(Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), i), Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b => Nt.Res.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), w => Nt.Res.state(Gv9.State.store(own9, Me0.State.paged(s, q), b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), b => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q, p, Me0.plus.mono(Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, s, a, ls), i, expr(own9, a, ls, s, p, q, le, l)), +b => Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, Me0.State.paged(s, q), b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), q, p, expr(own9, e, ls, s, p, q, le, l), +w => Me0.state(Gv9.State.store(own9, Me0.State.paged(s, q), b, w), Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), q, p, store.next(own9, s, b, w, p, q, le, l), +s2 => +l2 => run(own9, n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.set{+i, +e, +d} +k:
      Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, ls, Nt.State.set(Me0.State.paged(s, q), i, w), fs), w => Gv9.Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs), q, p, expr(own9, e, ls, s, p, q, le, l), +w => set.run(own9, n0, d, ls, s, fs, i, w, p, q, Me0.set.next(s, i, w, p, q, l), l2 => run(own9, n0, d, ls, Nt.State.set(s, i, w), fs, p, q, le, all, k, l2)))
    case +n0 Nt.Ins.put{+a, +x, +e, +d} +k:
      Me0.place(Nt.Wd.place(Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, Me0.State.paged(s, q), x, ls)), Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)), pl => Nt.Res.byte(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), b => Nt.Res.state(Gv9.State.put(own9, Me0.State.paged(s, q), pl, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), pl => Nt.Res.byte(Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, s, pl, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q, p, Me0.place.mono(Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, Me0.State.paged(s, q), x, ls), Gv9.State.exp(own9, s, x, ls), expr(own9, a, ls, s, p, q, le, l), expr(own9, x, ls, s, p, q, le, l)), +pl => Me0.byte(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, Me0.State.paged(s, q), pl, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), b => Nt.Res.state(Gv9.State.put(own9, s, pl, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), q, p, expr(own9, e, ls, s, p, q, le, l), +b => Me0.state(Gv9.State.put(own9, Me0.State.paged(s, q), pl, b), Gv9.State.put(own9, s, pl, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), q, p, put.next(own9, s, pl, b, p, q, le, l), +s2 => +l2 => run(own9, n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.grow{+e, +d} Tuple{ge, +k}:
      grows(own9, e, ls, s, d, d0 => w => s2 => Gv9.Ins.run(own9, n0, d0, Nt.Wds.snoc(ls, w), s2, fs), d0 => w => s2 => Gv9.Ins.run(own9, n0, d0, Nt.Wds.snoc(ls, w), s2, fs), p, q, le, l, ge, +w => +s2 => +l2 => run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2))
    case +n0 Nt.Ins.flat_get{+e, +d} +k:
      flat.get.run(own9, n0, e, d, ls, s, fs, p, q, Me0.flat.word(s, q), Me0.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls)), Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), q, p, Me0.get.mono(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), expr(own9, e, ls, s, p, q, le, l)), +w => run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l)))
    case +n0 Nt.Ins.flat_set{+a, +e, +d} +k:
      flat.set.run(own9, n0, a, e, d, ls, s, fs, p, q, Me0.flat.word(s, q), Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Me0.State.paged(s, q)), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), q, p, expr(own9, e, ls, s, p, q, le, l), +w => Me0.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Me0.State.paged(s, q)), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), q, p, Me0.flat.set.next(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), w), Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s, p, q, l, Me0.put.mono(Nt.State.flat(s), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, s, a, ls), w, expr(own9, a, ls, s, p, q, le, l))), +s2 => +l2 => run(own9, n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.flat_grow{+e, +d} +k:
      Me0.num(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(Me0.State.paged(s, q), k0), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, expr(own9, e, ls, s, p, q, le, l), +k0 => Me0.made(Nt.State.flat.grow(Me0.State.paged(s, q), k0), Nt.State.flat.grow(s, k0), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, Me0.flat.next(s, k0, p, q, l), +w => +s2 => +l2 => run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))
    case 0n Nt.Ins.call{_, _, _} _:
      {==}
    case 1n+(+m) Nt.Ins.call{+f, +es, +d} +k:
      Me0.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, Me0.State.paged(s, q), fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), q, p, exprs(own9, es, ls, s, p, q, le, l), +ws => Me0.coded(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, Me0.State.paged(s, q), fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Nt.Res.then(Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, Me0.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), Me0.find(fs, Nt.Fn.rt{f}, all)), +b => +kb => Me0.then(Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, Me0.State.paged(s, q), fs), Gv9.Go(own9, m, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, Bp.paged(Gv9.rule(own9), Nt.Fn.rt{f}, ws, s, Nt.Ins.run(m, b, ws, s, fs), Nt.Ins.run(m, b, ws, Me0.State.paged(s, q), fs), +ws2 => +t => Gv9.Ins.run(own9, m, b, ws2, t, fs), +ws2 => +t => Gv9.Ins.run(own9, m, b, ws2, t, fs), p, q, le, l, Me0.run(m, b, ws, s, fs, p, q, le, all, kb, l),
          +ws2 => +t => +l2 => run(own9, m, b, ws2, t, fs, p, q, le, all, kb, l2)), +w => +s2 => +l2 => run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d} +k:
      Me0.fix(Gv9.State.test(own9, Me0.State.paged(s, q), o, x, y, ls), Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs), u => Nt.Res.more{}, w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, q, p, tests(own9, o, x, y, ls, s, p, q, le, l), expr(own9, a, ls, s, p, q, le, l), +w => run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l), u => {==})
    case 1n+(+m) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} +k:
      Me0.fix(Gv9.State.test(own9, Me0.State.paged(s, q), o, x, y, ls), Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, Me0.State.paged(s, q), a, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), Me0.State.paged(s, q), fs), u => Nt.Res.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)))), q, p, tests(own9, o, x, y, ls, s, p, q, le, l), expr(own9, a, ls, s, p, q, le, l), +w => run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l),
        u => Me0.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), q, p, exprs(own9, es, ls, s, p, q, le, l), +ws => Me0.coded(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Gv9.Ins.run(own9, m, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, Me0.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), Bp.found(Gv9.rule(own9), fs, Nt.Fn.rt{f}, all)), +b => +kb => Me0.need(Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), Gv9.Ins.run(own9, m, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, run(own9, m, b, ws, s, fs, p, q, le, all, kb, l), +w => +s2 => +l2 => run(own9, 1n+m, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))))
    case 0n Nt.Ins.jump{_, _} _:
      {==}
    case 1n+(+m) Nt.Ins.jump{+f, +es} _:
      Me0.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), b => Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs)), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), b => Gv9.Ins.run(own9, m, b, ws, s, fs)), q, p, exprs(own9, es, ls, s, p, q, le, l), +ws => Me0.coded(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), b => Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), b => Gv9.Ins.run(own9, m, b, ws, s, fs), q, p, Me0.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws), Bp.found(Gv9.rule(own9), fs, f, all)), +b => +kb => run(own9, m, b, ws, s, fs, p, q, le, all, kb, l)))
    case 0n Nt.Ins.goto{_, _} _:
      {==}
    case 1n+(+m) Nt.Ins.goto{+i, +es} _:
      Me0.words(Gv9.State.exps(own9, Me0.State.paged(s, q), es, ls), Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.word(Gv9.State.exp(own9, Me0.State.paged(s, q), i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs))), ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, m, b, ws, s, fs))), q, p, exprs(own9, es, ls, s, p, q, le, l), +ws => Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), i, ls), Gv9.State.exp(own9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs)), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, m, b, ws, s, fs)), q, p, expr(own9, i, ls, s, p, q, le, l), +x => Me0.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, m, b, ws, Me0.State.paged(s, q), fs), b => Gv9.Ins.run(own9, m, b, ws, s, fs), q, p, Bp.named(Gv9.rule(own9), fs, Nt.Wd.fn(x), all), +b => +kb => run(own9, m, b, ws, s, fs, p, q, le, all, kb, l))))
    case _ Nt.Ins.ret{+e} _:
      Me0.word(Gv9.State.exp(own9, Me0.State.paged(s, q), e, ls), Gv9.State.exp(own9, s, e, ls), w => Nt.Res.ret{w, Me0.State.paged(s, q)}, w => Nt.Res.ret{w, s}, q, p, expr(own9, e, ls, s, p, q, le, l), +w => ({==}, l))
    case _ Nt.Ins.trap{} _:
      {==}
