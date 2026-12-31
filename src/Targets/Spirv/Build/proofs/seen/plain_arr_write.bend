# arr_write.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_write.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/arr_fast.bend as Aq
import ../../../../../Compiler/Runtime/proofs/arr_num.bend as An
import ./plain_arr_set.bend as Ast0
import ../../../../../Compiler/Runtime/proofs/arr_push.bend as Au
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as Ast
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Runtime/proofs/arr_ver.bend as Av
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Aw
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_look.bend as Al
import ../../../../../Compiler/Runtime/proofs/arr_log.bend as Alo
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace

def Next.is(+own9: Ow.Own, +s: Nt.State, +ls: List<&2, Nt.Wd>, +hw: Nt.Wd) -> Data:
  {Gv9.State.exp(own9, s, Me0.Next.exp(), ls) == Some{hw} : Maybe<&2, Nt.Wd>}

def next.with(+own9: Ow.Own, s: Nt.State, +f: Nt.Wd, +l1: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(own9, s, l1, hw)) -> Next.is(own9, Ao.With(s, f), l2, hw):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def next.wr(+own9: Ow.Own, ps: List<&2, Am.Put>, +s: Nt.State, +ls: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(own9, s, ls, hw)) -> Next.is(own9, Me0.Wr(ps, s), ls, hw):
  match ps:
    case Nil{}:
      h
    case Con{Am.Put{+x, +w}, +rest}:
      next.wr(own9, rest, Me0.Mark(s, x, w), ls, hw, next.with(own9, s, Ao.Wrote(Nt.State.flat(s), x, w), ls, ls, hw, h))

def next.ls(+own9: Ow.Own, s: Nt.State, +l1: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(own9, s, l1, hw)) -> Next.is(own9, s, l2, hw):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def Down.run(+own9: Ow.Own, +q: Nat, +w: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.tree.down()}, [w, Me0.Cnt(w), ii, v, Nt.Wd.nil{}], s, fs)

def New(+own9: Ow.Own, x: Me0.Case, +u: Nt.Res) -> Data:
  match x:
    case Me0.Case{q, w, nn, ii, v, +s, fs, +ds, +max, +k, +z, +hw}:
      Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Hp.Ex(Nat, a => Sp.And({u == Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t, Nt.Reg.hp(), hw)} : Nt.Res},
        Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), Sp.And(Next.is(own9, t, Nil{}, hw), A.Arr(xs, a, 0n, k, z)))))))))

def Out(+own9: Ow.Own, x: Me0.Case, +u: Nt.Res) -> Data:
  match x:
    case Me0.Case{+q, +w, +nn, +ii, +v, +s, +fs, +ds, +max, +k, +z, +hw}:
      Sp.Alt({u == Down.run(own9, q, w, ii, v, s, fs) : Nt.Res}, New(own9, Me0.Case{q, w, nn, ii, v, s, fs, ds, max, k, z, hw}, u))

def Goal(+own9: Ow.Own, +x: Me0.Case, +c: Nt.Ins, +more: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, c, Me0.Fuel(x), Me0.Loc(x, more), Me0.St(x), Me0.Fs(x), u), Out(own9, x, u)))

def old.args(+own9: Ow.Own, s: Nt.State, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +more: List<&2, Nt.Wd>, c: Me0.Counts(w)) -> {Gv9.State.exps(own9, s, [Rt.L(0n), Sl.Exp.count(Rt.L(0n)), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Con{w, Con{nn, Con{v, Con{ii, more}}}}) == Some{[w, Me0.Cnt(w), ii, v, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Some{w}, w, Nt.Wds.cons(Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}), Some{[ii, v, Nt.Wd.nil{}]}), [Me0.Cnt(w), ii, v, Nt.Wd.nil{}], {==}, Ao.cons(Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}), Me0.Cnt(w), Some{[ii, v, Nt.Wd.nil{}]}, [ii, v, Nt.Wd.nil{}], c, {==}))

def go.old(+own9: Ow.Own, x: Me0.Case, +more: List<&2, Nt.Wd>, c: Me0.Counts(Me0.Case.w(x))) -> Goal(own9, x, Me0.Old.code(), more):
  match x:
    case Me0.Case{+q, +w, +nn, +ii, +v, +s, +fs, +ds, +max, +k, +z, +hw}:
      (Down.run(own9, q, w, ii, v, s, fs), (([w, Me0.Cnt(w), ii, v, Nt.Wd.nil{}], (old.args(own9, s, w, nn, ii, v, more, c), {==})), Inl{{==}}))

def go.if(+own9: Ow.Own, b: Bool, +x: Me0.Case, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +more: List<&2, Nt.Wd>, t: {Gv9.State.test(own9, Me0.St(x), o, e, f, Me0.Loc(x, more)) == Some{b} : Maybe<&2, Bool>}, g: Goal(own9, x, Me0.Pick(b, c, d), more)) -> Goal(own9, x, Nt.Ins.if{o, e, f, c, d}, more):
  match b g:
    case True{} Tuple{+u, Tuple{a, out}}:
      (u, (Inl{(t, a)}, out))
    case False{} Tuple{+u, Tuple{a, out}}:
      (u, (Inr{(t, a)}, out))

def go.let(+own9: Ow.Own, +x: Me0.Case, +e: Nt.Exp, +d: Nt.Ins, +more: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Gv9.State.exp(own9, Me0.St(x), e, Me0.Loc(x, more)) == Some{w} : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, d, Me0.Fuel(x), Nt.Wds.snoc(Me0.Loc(x, more), w), Me0.St(x), Me0.Fs(x), u), Out(own9, x, u)))) -> Goal(own9, x, Nt.Ins.let{e, d}, more):
  (+u, (a, out)) = g
  (u, ((w, (t, a)), out))

def go.get(+own9: Ow.Own, +x: Me0.Case, +e: Nt.Exp, +d: Nt.Ins, +more: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, t: {Gv9.State.exp(own9, Me0.St(x), e, Me0.Loc(x, more)) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, in: Ao.In(Nt.State.flat(Me0.St(x)), a), has: A.Is(Nt.Flat.ws(Nt.State.flat(Me0.St(x))), a, w),
  g: Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, d, Me0.Fuel(x), Nt.Wds.snoc(Me0.Loc(x, more), w), Me0.St(x), Me0.Fs(x), u), Out(own9, x, u)))) -> Goal(own9, x, Rt.Get(e, d), more):
  (+u, (d0, out)) = g
  (u, ((w, (Ao.fetch(Me0.St(x), Nt.State.flat(Me0.St(x)), Gv9.State.exp(own9, Me0.St(x), e, Me0.Loc(x, more)), a, w, {==}, t, in, has), d0)), out))

def put.does(+own9: Ow.Own, +u: Nt.State, +q: Nat, +a: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +x: Nat, +w: Nt.Wd, +end: Nat, +en: {end == A.Flat.end(Nt.State.flat(u)) : Nat}, ha: {Gv9.State.exp(own9, u, a, ls) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}, he: {Gv9.State.exp(own9, u, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, in: Sp.Le(1n+x, end),
  d: D0.Does(own9, c, q, ls, Me0.Mark(u, x, w), fs, r)) -> D0.Does(own9, Rt.Put(a, e, c), q, ls, u, fs, r):
  (w, (Me0.Mark(u, x, w), (he, (Ao.store(u, Nt.State.flat(u), Gv9.State.exp(own9, u, a, ls), x, w, {==}, ha, (%en : Sp.Le(1n+x, _); in)), d))))

def b.at(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +h: {Nt.Wds.get(ls, 5n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, u, Me0.B(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, 5n), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h, {==}, Ag.sh.adr(t, b, fb))

def b.more(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +n: Nat, +b: Nat, +h: {Gv9.State.exp(own9, u, Me0.B(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}) -> {Gv9.State.exp(own9, u, Rt.Plus(Me0.B(), Rt.N(n)), ls) == Some{Nt.Wd.adr{Nat.add(n, b)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e:
      Ao.op.at(Nt.Op.plus{}, Gv9.State.exp(own9, Nt.State{m1, g1, p1, x1, o1}, Me0.B(), ls), Some{Nt.Wd.num{n}}, Nt.Wd.adr{b}, Nt.Wd.num{n}, Some{Nt.Wd.adr{Nat.add(n, b)}}, e, {==}, Ao.plus(b, n, Nat.add(n, b), {==}, f))

def i.at(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +ii: Nt.Wd, +i: Nat, +ni: Aq.Num.is(ii, i), +h: {Nt.Wds.get(ls, 3n) == Some{ii} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, u, Me0.I(), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.num{}, Nt.Wds.get(ls, 3n), Some{Nt.Wd.none{}}, ii, Nt.Wd.none{}, Some{Nt.Wd.num{i}}, h, {==}, ni)

def e.at(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +i: Nat, +b: Nat, +h: {Gv9.State.exp(own9, u, Rt.Plus(Me0.B(), Rt.N(3n)), ls) == Some{Nt.Wd.adr{3n+b}} : Maybe<&2, Nt.Wd>}, +g: {Gv9.State.exp(own9, u, Me0.I(), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.add(i, 3n+b)) == True{} : Bool}) ->
  {Gv9.State.exp(own9, u, Rt.Plus(Rt.Plus(Me0.B(), Rt.N(3n)), Me0.I()), ls) == Some{Nt.Wd.adr{Nat.add(i, 3n+b)}} : Maybe<&2, Nt.Wd>}:
  match u h g:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      Ao.op.at(Nt.Op.plus{}, Gv9.State.exp(own9, u1, Rt.Plus(Me0.B(), Rt.N(3n)), ls), Gv9.State.exp(own9, u1, Me0.I(), ls), Nt.Wd.adr{3n+b}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, 3n+b)}}, e1, e2, Ao.plus(3n+b, i, Nat.add(i, 3n+b), {==}, f))

def sum.at(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +c: Nat, +m: Nat, +h: Me0.Num2(ls, 8n, c), +g: Me0.Num2(ls, 9n, m), +f: {Nt.Nat.fits(Nat.add(m, c)) == True{} : Bool}) -> {Gv9.State.exp(own9, u, Rt.Add(Rt.L(8n), Rt.L(9n)), ls) == Some{Nt.Wd.num{Nat.add(m, c)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, 8n), Nt.Wds.get(ls, 9n), Nt.Wd.num{c}, Nt.Wd.num{m}, Some{Nt.Wd.num{Nat.add(m, c)}}, h, g, Ao.add(c, m, Nat.add(m, c), {==}, f))

def test.of(+own9: Ow.Own, u: Nt.State, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +y: Nt.Wd, +b: Bool, +h: {Gv9.State.exp(own9, u, e, ls) == Some{x} : Maybe<&2, Nt.Wd>}, +g: {Gv9.State.exp(own9, u, f, ls) == Some{y} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, u, o, e, f, ls) == Some{b} : Maybe<&2, Bool>}:
  match u h g:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      Ao.test.at(o, Gv9.State.exp(own9, u1, e, ls), Gv9.State.exp(own9, u1, f, ls), x, y, Some{b}, e1, e2, t)

def imm.at(+own9: Ow.Own, u: Nt.State, +w: Nt.Wd, -ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, u, Rt.W(w), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def c.at(+own9: Ow.Own, u: Nt.State, -ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, u, Rt.A(5n), ls) == Some{Nt.Wd.adr{5n}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def ret.at(+own9: Ow.Own, u: Nt.State, +ls: List<&2, Nt.Wd>, +q: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool}, +hq: {Nt.Wds.get(ls, 13n) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +hn: Me0.Num2(ls, 7n, Nt.Flat.size(k))) ->
  {Gv9.State.exp(own9, u, Nt.Exp.op{Nt.Op.arr{}, Rt.L(13n), Rt.L(7n)}, ls) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.arr{}, Nt.Wds.get(ls, 13n), Nt.Wds.get(ls, 7n), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k, True{}}}, hq, hn, An.whole(q, k, deep, f8))

def adr.plus(+own9: Ow.Own, u: Nt.State, +j: Nat, +q: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, q)) == True{} : Bool}) -> {Gv9.State.exp(own9, u, Rt.Plus(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, q)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.adr{q}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, q)}}, h, {==}, Ao.plus(q, k, Nat.add(k, q), {==}, fk))

def end.does(+own9: Ow.Own, +u: Nt.State, +q1: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +k: Nat, +q: Nat, +hw: Nt.Wd, next: Next.is(own9, u, Con{w, ls}, hw), +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool},
  +hq: {Nt.Wds.get(Con{w, ls}, 13n) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +hn: Me0.Num2(Con{w, ls}, 7n, Nt.Flat.size(k))) ->
  D0.Does(own9, Me0.End.code(), q1, Con{w, ls}, u, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(u, Nt.Reg.hp(), hw)}):
  +t = Nt.State.set(u, Nt.Reg.hp(), hw)
  (hw, (next, (Nt.Wd.arr{q, 0n, k, True{}}, (ret.at(own9, t, Con{w, ls}, q, k, deep, f8, hq, hn), {==}))))

def puts.does(+own9: Ow.Own, +s: Nt.State, +q1: Nat, +a0: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, +c: Nat, +m: Nat, +q: Nat, +x: Nat, +w0: Nt.Wd, +fs: List<&2, Nt.Fun>, +hw: Nt.Wd, +next: Next.is(own9, s, Nil{}, hw), +ni: Aq.Num.is(ii, i), +deep: Sp.Le(k, Nt.Flat.depth()), +end: Nat, +en: {end == A.Flat.end(Nt.State.flat(s)) : Nat}, low: Me0.Low(b, a, i, c, q, x, end)) ->
  D0.Does(own9, Me0.Lets.code(), q1, Me0.Lw(Nt.Wd.arr{a0, s0, k, ou}, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0]), s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Me0.Wr(Au.Then(Me0.Ents.puts(t, b, a, i, w0, c, q), Me0.Last.puts(b, v, x, q)), s), Nt.Reg.hp(), hw)}):
  (+l1, (+l2, (+l3, (+l4, (+fa, cap0))))) = low
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +w = {Nt.Wd.arr{a0, s0, k, ou} : Nt.Wd}
  +l0 = Me0.Lw(w, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0])
  +l = Me0.Lw(w, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q}])
  +r = {Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Me0.Wr(Au.Then(Me0.Ents.puts(t, b, a, i, w0, c, q), Me0.Last.puts(b, v, x, q)), s), Nt.Reg.hp(), hw)} : Nt.Res}
  +p1 = {[Am.Put{q, A.Sh.wd(t, b)}] : List<&2, Am.Put>}
  +p2 = {Con{Am.Put{q, A.Sh.wd(t, b)}, [Am.Put{1n+q, Nt.Wd.num{a}}]} : List<&2, Am.Put>}
  +p3 = {Con{Am.Put{q, A.Sh.wd(t, b)}, Con{Am.Put{1n+q, Nt.Wd.num{a}}, [Am.Put{2n+q, Nt.Wd.num{i}}]}} : List<&2, Am.Put>}
  +p4 = Au.Entry(A.Ent{t, b, a, i, [w0]}, q)
  +p5 = Me0.Ents.puts(t, b, a, i, w0, c, q)
  +p6 = Au.Then(p5, [Am.Put{x, v}])
  +p7 = Au.Then(p5, Me0.Last.puts(b, v, x, q))
  +fq4 = {Ft.below(4n+q, end, cap, l1) : Me0.Fit(4n+q)}
  +fq = {Ft.below(q, end, cap, L.le.trim(0n, 4n, q, end, {==}, l1)) : Me0.Fit(q)}
  +i1 = {L.le.trim(2n, 4n, q, end, {==}, l1) : Sp.Le(2n+q, end)}
  +i0 = {L.le.trim(1n, 4n, q, end, {==}, l1) : Sp.Le(1n+q, end)}
  +i2 = {L.le.trim(3n, 4n, q, end, {==}, l1) : Sp.Le(3n+q, end)}
  +fb = {Ft.below(b, end, cap, L.le.trim(0n, 3n, b, end, {==}, l3)) : Me0.Fit(b)}
  +ib = {L.le.trim(1n, 3n, b, end, {==}, l3) : Sp.Le(1n+b, end)}
  +fc = {Ft.below(c, end, cap, L.le.trim(0n, 3n, c, end, {==}, l2)) : Me0.Fit(c)}
  +fc2 = {Ft.below(2n+c, end, cap, L.le.trim(2n, 3n, c, end, {==}, l2)) : Me0.Fit(2n+c)}
  (Nt.Wd.adr{q}, (Ast0.adr.loc(own9, s, 10n, q, l0, {==}, fq), put.does(own9, s, q1, Rt.L(13n), Rt.L(5n), Rt.Put(Me0.Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Me0.Q(2n), Me0.I(), Rt.Put(Me0.Q(3n), Rt.L(12n), Rt.Put(Me0.C(2n), Me0.More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code())))))), l, fs, r, q, A.Sh.wd(t, b), end, en, Ast0.loc.exp(own9, s, 13n, l, Nt.Wd.adr{q}, {==}), Ast0.loc.exp(own9, s, 5n, l, A.Sh.wd(t, b), {==}), i0,
    put.does(own9, Me0.Wr(p1, s), q1, Me0.Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Me0.Q(2n), Me0.I(), Rt.Put(Me0.Q(3n), Rt.L(12n), Rt.Put(Me0.C(2n), Me0.More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code()))))), l, fs, r, 1n+q, Nt.Wd.num{a}, end, Me0.wr.en(p1, s, end, en), adr.plus(own9, Me0.Wr(p1, s), 13n, q, 1n, l, {==}, Ft.below(1n+q, end, cap, i0)), Ast0.num.loc(own9, Me0.Wr(p1, s), 4n, a, l, {==}, fa), i1,
      put.does(own9, Me0.Wr(p2, s), q1, Me0.Q(2n), Me0.I(), Rt.Put(Me0.Q(3n), Rt.L(12n), Rt.Put(Me0.C(2n), Me0.More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code())))), l, fs, r, 2n+q, Nt.Wd.num{i}, end, Me0.wr.en(p2, s, end, en), adr.plus(own9, Me0.Wr(p2, s), 13n, q, 2n, l, {==}, Ft.below(2n+q, end, cap, i1)), i.at(own9, Me0.Wr(p2, s), l, ii, i, ni, {==}), i2,
        put.does(own9, Me0.Wr(p3, s), q1, Me0.Q(3n), Rt.L(12n), Rt.Put(Me0.C(2n), Me0.More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code()))), l, fs, r, 3n+q, w0, end, Me0.wr.en(p3, s, end, en), adr.plus(own9, Me0.Wr(p3, s), 13n, q, 3n, l, {==}, Ft.below(3n+q, end, cap, i2)), Ast0.loc.exp(own9, Me0.Wr(p3, s), 12n, l, w0, {==}), l1,
          put.does(own9, Me0.Wr(p4, s), q1, Me0.C(2n), Me0.More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code())), l, fs, r, 2n+c, Nt.Wd.num{4n+q}, end, Me0.wr.en(p4, s, end, en), Ast0.adr.more(own9, Me0.Wr(p4, s), 8n, c, 2n, l, Ast0.adr.loc(own9, Me0.Wr(p4, s), 8n, c, l, {==}, fc), fc2), Ast0.add.loc(own9, Me0.Wr(p4, s), 10n, q, 4n, l, {==}, fq4), l2,
            put.does(own9, Me0.Wr(p5, s), q1, Rt.L(11n), Rt.L(2n), Rt.Put(Me0.B(), Rt.L(10n), Me0.End.code()), l, fs, r, x, v, end, Me0.wr.en(p5, s, end, en), Ast0.loc.exp(own9, Me0.Wr(p5, s), 11n, l, Nt.Wd.adr{x}, {==}), Ast0.loc.exp(own9, Me0.Wr(p5, s), 2n, l, v, {==}), l4,
              put.does(own9, Me0.Wr(p6, s), q1, Me0.B(), Rt.L(10n), Me0.End.code(), l, fs, r, b, Nt.Wd.num{q}, end, Me0.wr.en(p6, s, end, en), b.at(own9, Me0.Wr(p6, s), l, t, b, fb, {==}), Ast0.loc.exp(own9, Me0.Wr(p6, s), 10n, l, Nt.Wd.num{q}, {==}), ib,
                end.does(own9, Me0.Wr(p7, s), q1, w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{a}, Con{Nt.Wd.num{Nt.Flat.size(k)}, [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q}]}}}}}}}, fs, k, q, hw, next.wr(own9, p7, s, l, hw, next.ls(own9, s, Nil{}, l, hw, next)), deep, Ft.eight(q, end, cap, i0), {==}, {==}))))))))))

def Args(+own9: Ow.Own, +s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd) -> Data:
  Sp.And(Next.is(own9, s, Nil{}, hw), Sp.And(Aq.Num.is(ii, i), Sp.And(A.Row.is(1n, [v]), Sp.And(Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), A.Flat.is(Nt.State.flat(s), ds, max)))))

def new.of(+own9: Ow.Own, +s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +hw: Nt.Wd, +q1: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +fs: List<&2, Nt.Fun>, +ps: List<&2, Am.Put>, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +i: Nat, +w0: Nt.Wd, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  +next: Next.is(own9, s, Nil{}, hw), +ez: {At.Tree.put(k, i, A.Row.tree(A.Sh.one(), [v]), A.Els.tree(A.Sh.one(), k, 0n, es)) == z : Sp.Tree}, h: Av.Newest(ds, Nt.State.flat(Me0.Wr(ps, s)), max, b, Au.Pushed(A.Sh.one(), k, es, us, q, i, [w0], [v]))) -> New(own9, Me0.Case{q1, w, nn, ii, v, s, fs, ds, max, k, z, hw}, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Me0.Wr(ps, s), Nt.Reg.hp(), hw)}):
  (+ys, (flat, (af, has))) = h
  (Me0.Wr(ps, s), (ys, (q, ({==}, (Me0.wr.moves(ps, s), (flat, (af, (next.wr(own9, ps, s, Nil{}, hw, next), (%ez : A.Arr(ys, q, 0n, k, _); Ast.arr.push(ys, b, A.Sh.one(), k, es, us, q, [w0], i, [v], lt, len, has))))))))))

def el.word(+own9: Ow.Own, +q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +blk: Me0.Blk(ds, Nt.State.flat(s), b, k, es, us, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +cx: Ast.Chunked(Nt.State.flat(s), ds, max, c, m, vs, 1n),
  +w0: Nt.Wd, +get: {A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, +isw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Nat.add(i, 3n+b), w0), +low: Me0.Low(b, A.Olds.top(us, 2n+b), i, c, A.Ents.end(vs, c), Nat.add(i, 3n+b), A.Flat.end(Nt.State.flat(s)))) ->
  Goal(own9, Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Me0.El.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}])):
  (+next, (+ni, (+rv, (cap0, flat)))) = args
  (+has, (+lt, (+len, (+deep, fa0)))) = blk
  (_, (_, (+l3, (+l4, _)))) = low
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +fa = {fa0 : Me0.Fit(A.Olds.top(us, 2n+b))}
  +a = A.Olds.top(us, 2n+b)
  +q = A.Ents.end(vs, c)
  +x = Nat.add(i, 3n+b)
  +n = Nt.Flat.size(k)
  +t = A.Sh.one()
  +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
  +m6 = Me0.Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
  +m7 = Me0.Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}, Nt.Wd.adr{x}])
  +l6 = Me0.Loc(o, m6)
  +fb = {Ft.below(b, end, cap, L.le.trim(0n, 3n, b, end, {==}, l3)) : Me0.Fit(b)}
  +fx = {Ft.below(x, end, cap, L.le.trim(0n, 1n, x, end, {==}, l4)) : Me0.Fit(x)}
  +p5 = Me0.Ents.puts(t, b, a, i, w0, c, q)
  +ps = Au.Then(p5, Me0.Last.puts(b, v, x, q))
  +u = {Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Me0.Wr(ps, s), Nt.Reg.hp(), hw)} : Nt.Res}
  +h2 = {(%Equal.sym(Nat, Nat.mul(i, 1n), i, Li.mul.one(i)) : Aw.Has(Nt.State.flat(Me0.Wr(p5, s)), Me0.Last.puts(b, v, Nat.add(_, 3n+b), q), Nt.State.flat(Me0.Wr(Me0.Last.puts(b, v, Nat.add(i, 3n+b), q), Me0.Wr(p5, s)))); Me0.wr.has(Me0.Last.puts(b, v, x, q), Me0.Wr(p5, s))) : Aw.Has(Nt.State.flat(Me0.Wr(p5, s)), Au.Newer(1n, b, i, [v], q), Nt.State.flat(Me0.Wr(ps, s)))}
  go.let(own9, o, Rt.Plus(Rt.Plus(Me0.B(), Rt.N(3n)), Me0.I()), Rt.Get(Rt.L(11n), Me0.Lets.code()), m6, Nt.Wd.adr{x}, e.at(own9, s, l6, i, b, b.more(own9, s, l6, 3n, b, b.at(own9, s, l6, t, b, fb, {==}), Ft.below(3n+b, end, cap, l3)), i.at(own9, s, l6, ii, i, ni, {==}), fx),
    go.get(own9, o, Rt.L(11n), Me0.Lets.code(), m7, x, w0, Ast0.loc.exp(own9, s, 11n, Me0.Loc(o, m7), Nt.Wd.adr{x}, {==}), l4, isw,
      (u, (puts.does(own9, s, q1, a, 0n, k, ou, nn, ii, v, t, b, a, i, c, 3n+m, q, x, w0, fs, hw, next, ni, deep, end, {==}, low),
        Inr{new.of(own9, s, ds, max, k, Me0.Put.tree(k, i, v, t, 0n, es), hw, q1, Nt.Wd.arr{a, 0n, k, ou}, nn, ii, v, fs, ps, b, es, us, q, i, w0, lt, len, next, {==},
          Ast.mem.push(f, Nt.State.flat(Me0.Wr(p5, s)), Nt.State.flat(Me0.Wr(ps, s)), ds, max, c, m, vs, b, t, k, es, us, i, [w0], [v], Me0.wr.has(p5, s), h2, rv, {==}, cx, (has, (get, lt))))}))))

def log.cmp(+own9: Ow.Own, +q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +blk: Me0.Blk(ds, Nt.State.flat(s), b, k, es, us, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +hc: A.Dir.has(ds, c, A.Log{m, vs}), +w0: Nt.Wd, +get: {A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, +isw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Nat.add(i, 3n+b), w0), +l4: Sp.Le(1n+Nat.add(i, 3n+b), A.Flat.end(Nt.State.flat(s))), +l3: Sp.Le(3n+b, A.Flat.end(Nt.State.flat(s))),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +fa: Me0.Fit(A.Olds.top(us, 2n+b)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +l2: Sp.Le(3n+c, A.Flat.end(Nt.State.flat(s))), +fe: Me0.Fit(4n+A.Ents.end(vs, c)), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(Nt.State.flat(s))),
  cmp: Sp.Alt(Sp.Le(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), 4n+A.Ents.end(vs, c)))) -> Goal(own9, Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), Me0.Old.code(), Me0.El.code()), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}])):
  match cmp:
    case Inl{+room}:
      +q = A.Ents.end(vs, c)
      +end = A.Flat.end(Nt.State.flat(s))
      +z = Nat.add(3n+m, c)
      +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m3 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
      +l = Me0.Loc(o, m3)
      go.if(own9, False{}, o, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), Me0.Old.code(), Me0.El.code(), m3, test.of(own9, s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), l, Nt.Wd.num{z}, Nt.Wd.num{4n+q}, False{}, sum.at(own9, s, l, c, 3n+m, {==}, {==}, Ft.below(z, end, cap, hi)), Ast0.add.loc(own9, s, 10n, q, 4n, l, {==}, fe), O.less.no(z, 4n+q, room)),
        el.word(own9, q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, c, m, vs, (flat, (hc, room)), w0, get, isw, Me0.low.of(b, A.Olds.top(us, 2n+b), i, c, q, Nat.add(i, 3n+b), z, end, room, hi, l2, l3, l4, fa, cap)))
    case Inr{+none}:
      +q = A.Ents.end(vs, c)
      +end = A.Flat.end(Nt.State.flat(s))
      +z = Nat.add(3n+m, c)
      +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m3 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
      +l = Me0.Loc(o, m3)
      go.if(own9, True{}, o, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), Me0.Old.code(), Me0.El.code(), m3, test.of(own9, s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), l, Nt.Wd.num{z}, Nt.Wd.num{4n+q}, True{}, sum.at(own9, s, l, c, 3n+m, {==}, {==}, Ft.below(z, end, cap, hi)), Ast0.add.loc(own9, s, 10n, q, 4n, l, {==}, fe), O.less.yes(z, 4n+q, none)), go.old(own9, o, m3, Me0.cnt.arr(A.Olds.top(us, 2n+b), 0n, k, ou)))

def log.does(+own9: Ow.Own, +q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +blk: Me0.Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: Me0.El(Nt.State.flat(s), b, es, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +hc: A.Dir.has(ds, c, A.Log{m, vs}), at: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))),
  cmp: Sp.Alt(Sp.Le(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), 4n+A.Ents.end(vs, c)))) -> Goal(own9, Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Me0.Log.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}])):
  (_, (_, (_, (cap0, +flat)))) = args
  (_, (_, (_, (_, fa0)))) = blk
  (+w0, (+get, (+isw, (+l4, +l3)))) = el
  (((fine0, _), (_, (+i1, (+i2, _)))), (_, hi0)) = at
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +fa = {fa0 : Me0.Fit(A.Olds.top(us, 2n+b))}
  +q = A.Ents.end(vs, c)
  +fine = {fine0 : Sp.Le(q, 3n+Nat.add(m, c))}
  +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), end)}
  +t = A.Sh.one()
  +a = A.Olds.top(us, 2n+b)
  +n = Nt.Flat.size(k)
  +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
  +m1 = Me0.Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}])
  +m2 = Me0.Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}])
  +m3 = Me0.Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
  +l2 = {L.le.skip(3n, m, c, end, hi) : Sp.Le(3n+c, end)}
  +c1 = {L.le.trim(2n, 3n, c, end, {==}, l2) : Sp.Le(2n+c, end)}
  +c0 = {L.le.trim(1n, 3n, c, end, {==}, l2) : Sp.Le(1n+c, end)}
  +fc = {Ft.below(c, end, cap, L.le.trim(0n, 3n, c, end, {==}, l2)) : Me0.Fit(c)}
  +fe = {Me0.more.fit(4n, q, m, c, end, cap, Me0.few.four(), fine, hi) : Me0.Fit(4n+q)}
  go.get(own9, o, Me0.C(1n), Rt.Get(Me0.C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), Me0.Old.code(), Me0.El.code())), m1, 1n+c, Nt.Wd.num{3n+m}, Ast0.adr.more(own9, s, 8n, c, 1n, Me0.Loc(o, m1), Ast0.adr.loc(own9, s, 8n, c, Me0.Loc(o, m1), {==}, fc), Ft.below(1n+c, end, cap, c0)), c1, i1,
    go.get(own9, o, Me0.C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), Me0.More(), Me0.Old.code(), Me0.El.code()), m2, 2n+c, Nt.Wd.num{q}, Ast0.adr.more(own9, s, 8n, c, 2n, Me0.Loc(o, m2), Ast0.adr.loc(own9, s, 8n, c, Me0.Loc(o, m2), {==}, fc), Ft.below(2n+c, end, cap, c1)), l2, i2,
      log.cmp(own9, q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, c, m, vs, hc, w0, get, isw, l4, l3, flat, fa, cap, l2, fe, hi, cmp)))

def chunk.at(+own9: Ow.Own, +q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +blk: Me0.Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: Me0.El(Nt.State.flat(s), b, es, i), h: A.Chunk.at(ds, Nt.Flat.ws(Nt.State.flat(s)))) -> Goal(own9, Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Me0.Chunk.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])):
  match args h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +flat}}}} Inl{+z}:
      +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m0 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])
      +m1 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{0n}])
      go.get(own9, o, Rt.A(5n), Rt.Eq(Rt.L(8n), Rt.N(0n), Me0.Old.code(), Me0.Log.code()), m0, 5n, Nt.Wd.num{0n}, c.at(own9, s, Me0.Loc(o, m0)), Alo.flat.five(Nt.State.flat(s), ds, max, flat), z,
        go.if(own9, True{}, o, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Me0.Old.code(), Me0.Log.code(), m1, test.of(own9, s, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Me0.Loc(o, m1), Nt.Wd.num{0n}, Nt.Wd.num{0n}, True{}, Ast0.loc.exp(own9, s, 8n, Me0.Loc(o, m1), Nt.Wd.num{0n}, {==}), imm.at(own9, s, Nt.Wd.num{0n}, Me0.Loc(o, m1)), {==}), go.old(own9, o, m1, Me0.cnt.arr(A.Olds.top(us, 2n+b), 0n, k, ou))))
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +flat}}}} Inr{Tuple{+c, Tuple{+m, Tuple{+vs, Tuple{+hc, +i5}}}}}:
      +o = Me0.The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m0 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])
      +m1 = Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}])
      +at = {Ag.dir.is(ds, Nt.State.flat(s), max, c, A.Log{m, vs}, flat, hc) : Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s)))}
      go.get(own9, o, Rt.A(5n), Rt.Eq(Rt.L(8n), Rt.N(0n), Me0.Old.code(), Me0.Log.code()), m0, 5n, Nt.Wd.num{c}, c.at(own9, s, Me0.Loc(o, m0)), Alo.flat.five(Nt.State.flat(s), ds, max, flat), i5,
        go.if(own9, False{}, o, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Me0.Old.code(), Me0.Log.code(), m1, test.of(own9, s, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Me0.Loc(o, m1), Nt.Wd.num{c}, Nt.Wd.num{0n}, False{}, Ast0.loc.exp(own9, s, 8n, Me0.Loc(o, m1), Nt.Wd.num{c}, {==}), imm.at(own9, s, Nt.Wd.num{0n}, Me0.Loc(o, m1)),
          O.some(Bool, Nat.is_eq(c, 0n), False{}, Me0.zero.no(c, Me0.block.low(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s)), at)))),
          log.does(own9, q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, (a1, (a2, (a3, (a4, flat)))), blk, el, c, m, vs, hc, at, M.le.or(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)))))

def args.flat(+own9: Ow.Own, +s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(own9, s, ds, max, ii, i, v, hw)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (_, x)))) = args
  x

def args.cap(+own9: Ow.Own, +s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(own9, s, ds, max, ii, i, v, hw)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))):
  (_, (_, (_, (x, _)))) = args
  x

def same.at(+own9: Ow.Own, +q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +ej: {k == j : Nat}, +e0: {0n == s0 : Nat}, +blk: Me0.Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: Me0.El(Nt.State.flat(s), b, es, i)) ->
  Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Me0.Chunk.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(j)}])):
  %ej : Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Me0.Chunk.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(_)}]))
  %e0 : Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), _, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Me0.Chunk.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}]))
  chunk.at(own9, q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, el, Alo.flat.chunk(Nt.State.flat(s), ds, max, args.flat(own9, s, ds, max, ii, i, v, hw, args)))

def whole.known(+own9: Ow.Own, +q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +size: Me0.Size(s0, k, j, es, i), +has: A.Dir.has(ds, b, A.Blk{A.Sh.one(), j, es, us}), +fa: Me0.Fit(A.Olds.top(us, 2n+b)), +el: Me0.El(Nt.State.flat(s), b, es, i), h: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) ->
  Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Chunk.code(), Me0.Old.code()), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(j)}])):
  match size h:
    case Tuple{+lt, Tuple{+fit, Tuple{+len, Tuple{+dk, +dj}}}} Inl{+e}:
      +a = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
      +m1 = Me0.Lm(A.Sh.one(), b, a, [Nt.Wd.num{Nt.Flat.size(j)}])
      +w = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      +es1 = {K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}}
      +ej = {Ast.size.inj(k, j, dk, dj, es1) : {k == j : Nat}}
      +lk = {Equal.trans(Nat, A.Els.len(es), Nt.Flat.size(j), Nt.Flat.size(k), len, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), es1)) : {A.Els.len(es) == Nt.Flat.size(k) : Nat}}
      +e0 = {Ast.zero.of(Nt.Flat.size(k), s0, (%lk : Sp.Le(Nat.add(Nt.Flat.size(k), s0), _); fit)) : {0n == s0 : Nat}}
      go.if(own9, True{}, o, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Chunk.code(), Me0.Old.code(), m1, test.of(own9, s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Loc(o, m1), Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{Nt.Flat.size(j)}, True{}, Ast0.cw.of(own9, s, s, w, Nt.Flat.size(k), [nn, v, ii, Nt.Wd.adr{a}, A.Sh.wd(A.Sh.one(), b), Nt.Wd.num{a}, Nt.Wd.num{Nt.Flat.size(j)}], Ast0.count.w(own9, s, a, s0, k, ou, dk)), Ast0.loc.exp(own9, s, 7n, Me0.Loc(o, m1), Nt.Wd.num{Nt.Flat.size(j)}, {==}), O.some(Bool, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, e)),
        same.at(own9, q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, ej, e0, ((%Equal.sym(Nat, k, j, ej) : A.Dir.has(ds, b, A.Blk{A.Sh.one(), _, es, us}); has), (lt, (lk, (dk, fa)))), el))
    case Tuple{+lt, Tuple{+fit, Tuple{+len, Tuple{+dk, +dj}}}} Inr{+e}:
      +a = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
      +m1 = Me0.Lm(A.Sh.one(), b, a, [Nt.Wd.num{Nt.Flat.size(j)}])
      +w = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      go.if(own9, False{}, o, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Chunk.code(), Me0.Old.code(), m1, test.of(own9, s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Loc(o, m1), Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{Nt.Flat.size(j)}, False{}, Ast0.cw.of(own9, s, s, w, Nt.Flat.size(k), [nn, v, ii, Nt.Wd.adr{a}, A.Sh.wd(A.Sh.one(), b), Nt.Wd.num{a}, Nt.Wd.num{Nt.Flat.size(j)}], Ast0.count.w(own9, s, a, s0, k, ou, dk)), Ast0.loc.exp(own9, s, 7n, Me0.Loc(o, m1), Nt.Wd.num{Nt.Flat.size(j)}, {==}), O.some(Bool, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, e)),
        go.old(own9, o, m1, Me0.cnt.arr(a, s0, k, ou)))

def whole.at(+own9: Ow.Own, +q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +size: Me0.Size(s0, k, j, es, i), +has: A.Dir.has(ds, b, A.Blk{A.Sh.one(), j, es, us}), +fa: Me0.Fit(A.Olds.top(us, 2n+b)), +l3: Sp.Le(3n+b, A.Flat.end(Nt.State.flat(s))), +sw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), +el: Me0.El(Nt.State.flat(s), b, es, i)) ->
  Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Me0.Whole.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), Nil{})):
  +a = A.Olds.top(us, 2n+b)
  +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
  +m0 = Me0.Lm(A.Sh.one(), b, a, Nil{})
  +end = A.Flat.end(Nt.State.flat(s))
  +cap = {args.cap(own9, s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
  +l2 = {L.le.trim(2n, 3n, b, end, {==}, l3) : Sp.Le(2n+b, end)}
  +l1 = {L.le.trim(1n, 3n, b, end, {==}, l3) : Sp.Le(1n+b, end)}
  +l0 = {L.le.trim(0n, 3n, b, end, {==}, l3) : Sp.Le(b, end)}
  go.get(own9, o, Rt.Plus(Me0.B(), Rt.N(1n)), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Me0.Chunk.code(), Me0.Old.code()), m0, 1n+b, Nt.Wd.num{Nt.Flat.size(j)}, b.more(own9, s, Me0.Loc(o, m0), 1n, b, b.at(own9, s, Me0.Loc(o, m0), A.Sh.one(), b, Ft.below(b, end, cap, l0), {==}), Ft.below(1n+b, end, cap, l1)), l2, sw,
    whole.known(own9, q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, has, fa, el, Ae.known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))))

def one.at(+own9: Ow.Own, +q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +size: Me0.Size(s0, k, j, es, i), kn: Me0.Kn(Nt.State.flat(s), ds, A.Sh.one(), b, j, es, us)) ->
  Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Me0.Whole.code(), Me0.Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), Nil{})):
  (+lt, (+fit, (+len, _))) = size
  (+has, (+fa, (+l3, (+sw, (+hi, (+in, (+fe, _))))))) = kn
  +le = {L.lin([i, Nt.Flat.size(k), s0, A.Els.len(es)], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (fit, Unit{})), {==}) : Sp.Le(1n+i, A.Els.len(es))}
  whole.at(own9, q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, has, fa, l3, sw, Me0.el.at(Nt.State.flat(s), es, b, j, i, len, le, hi, in, fe, l3, Ae.get.some(es, i, le)))

def data.test(+own9: Ow.Own, +u: Nt.State, +ls: List<&2, Nt.Wd>, +k: List<&2, Word(8n)>, +r: Nat, +b: Bool, +n: Nat, +h: {Nt.Wds.get(ls, 5n) == Some{A.Sh.wd(A.Sh{k, r, b}, n)} : Maybe<&2, Nt.Wd>}, +g: {Nt.Test.run(Nt.Test.data{}, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  test.of(own9, u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}, b, Ast0.loc.exp(own9, u, 5n, ls, A.Sh.wd(A.Sh{k, r, b}, n), h), imm.at(own9, u, Nt.Wd.none{}, ls), g)

def row.at(+own9: Ow.Own, +q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), t: A.Sh, +size: Me0.Size(s0, k, j, es, i), +kn: Me0.Kn(Nt.State.flat(s), ds, t, b, j, es, us)) ->
  Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, t, es, i, hw), Me0.Row.code(), Me0.Lm(t, b, A.Olds.top(us, 2n+b), Nil{})):
  match t:
    case A.Sh{+x, +r, True{}}:
      +t1 = {A.Sh{x, r, True{}} : A.Sh}
      +a = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw)
      +m0 = Me0.Lm(t1, b, a, Nil{})
      go.if(own9, True{}, o, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Me0.Old.code(), Me0.Whole.code(), m0, data.test(own9, s, Me0.Loc(o, m0), x, r, True{}, b, {==}, {==}), go.old(own9, o, m0, Me0.cnt.arr(a, s0, k, ou)))
    case A.Sh{+x, +r, False{}}:
      +t1 = {A.Sh{x, r, False{}} : A.Sh}
      +a = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw)
      +m0 = Me0.Lm(t1, b, a, Nil{})
      +e = {Ace.sh.one(x, r, Me0.kn.fine(Nt.State.flat(s), ds, t1, b, j, es, us, kn)) : {t1 == A.Sh.one() : A.Sh}}
      go.if(own9, False{}, o, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Me0.Old.code(), Me0.Whole.code(), m0, data.test(own9, s, Me0.Loc(o, m0), x, r, False{}, b, {==}, {==}),
        (%Equal.sym(A.Sh, t1, A.Sh.one(), e) : Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, _, es, i, hw), Me0.Whole.code(), Me0.Lm(_, b, a, Nil{}));
          one.at(own9, q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, (%e : Me0.Kn(Nt.State.flat(s), ds, _, b, j, es, us); kn))))

def new.at(+own9: Ow.Own, +q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +size: Me0.Size(s0, k, j, ea, i), +kn: Me0.Kn(Nt.State.flat(s), ds, t, b, j, es, us), +e: {A.Olds.top(us, 2n+b) == a : Nat}, +ee: {es == ea : List<&2, A.Row()>}) ->
  Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Row.code(), Me0.Lt3(a, t, b, A.Olds.top(us, 2n+b))):
  %e : Goal(own9, Me0.At(q1, _, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Row.code(), Me0.Lt3(_, t, b, A.Olds.top(us, 2n+b)))
  %ee : Goal(own9, Me0.At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, t, _, i, hw), Me0.Row.code(), Me0.Lt3(A.Olds.top(us, 2n+b), t, b, A.Olds.top(us, 2n+b)))
  row.at(own9, q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, t, (%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Me0.Size(s0, k, j, _, i); size), kn)

def top.at(+own9: Ow.Own, +q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +fit: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(j) : Nat}, +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +kn: Me0.Kn(Nt.State.flat(s), ds, t, b, j, es, us), +fu: Me0.Fit(A.Olds.top(us, 2n+b)), h: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Top.code(), Me0.Lt3(a, t, b, A.Olds.top(us, 2n+b))):
  match h:
    case Inl{+e}:
      +u = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
      +m0 = Me0.Lt3(a, t, b, u)
      +ea1 = {K.eq.nat(u, a, e) : {u == a : Nat}}
      +ee = {Ag.vers.top(us, es, 2n+b, a, ea, e, at) : {es == ea : List<&2, A.Row()>}}
      go.if(own9, True{}, o, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Me0.Row.code(), Me0.Old.code(), m0, test.of(own9, s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Me0.Loc(o, m0), Nt.Wd.adr{u}, Nt.Wd.adr{a}, True{}, Ast0.adr.loc(own9, s, 6n, u, Me0.Loc(o, m0), {==}, fu), Ast0.loc.exp(own9, s, 4n, Me0.Loc(o, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u, a), True{}, e)),
        new.at(own9, q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, t, ea, i, hw, args, (lt, (fit, ((%ee : {A.Els.len(_) == Nt.Flat.size(j) : Nat}; len), (dk, dj)))), kn, ea1, ee))
    case Inr{+e}:
      +u = A.Olds.top(us, 2n+b)
      +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
      +m0 = Me0.Lt3(a, t, b, u)
      go.if(own9, False{}, o, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Me0.Row.code(), Me0.Old.code(), m0, test.of(own9, s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Me0.Loc(o, m0), Nt.Wd.adr{u}, Nt.Wd.adr{a}, False{}, Ast0.adr.loc(own9, s, 6n, u, Me0.Loc(o, m0), {==}, fu), Ast0.loc.exp(own9, s, 4n, Me0.Loc(o, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u, a), False{}, e)),
        go.old(own9, o, m0, Me0.cnt.arr(a, s0, k, ou)))

def adr.at(+own9: Ow.Own, u: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +ls: List<&2, Nt.Wd>, +f: Me0.Fit(a)) -> {Gv9.State.exp(own9, u, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k, ou}, ls}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), f)

def head.at(+own9: Ow.Own, +q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +head: Me0.Head(a, s0, k, ea, i), +mm: Al.Memory(ds, Nt.State.flat(s)), +bl: Ast.Block.of(Nt.State.flat(s), ds, t, b, j, es, us, a, ea),
  +is0: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))), +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b))) -> Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Write.code(), Nil{}):
  (+lt, (+fit, dk0)) = head
  (+has, (+at, (+dj, (+len, (+top, (+sw, (+l3, fu0))))))) = bl
  ((((fsh, _), (fe, _)), (_, (_, (_, ein)))), (_, hi)) = is0
  (+ha, held0) = word
  +dk = {dk0 : Sp.Le(k, Nt.Flat.depth())}
  +u = A.Olds.top(us, 2n+b)
  +fu = {fu0 : Me0.Fit(u)}
  +held = {held0 : Al.Held(ds, a, 1n)}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {args.cap(own9, s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, mm, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  +l1 = {L.le.trim(1n, 3n, b, end, {==}, l3) : Sp.Le(1n+b, end)}
  +l0 = {L.le.trim(0n, 3n, b, end, {==}, l3) : Sp.Le(b, end)}
  +o = Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
  +m1 = {[Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
  +m2 = {[Nt.Wd.adr{a}, A.Sh.wd(t, b)] : List<&2, Nt.Wd>}
  go.let(own9, o, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.Get(Rt.L(4n), Rt.Get(Me0.B(), Me0.Top.code())), Nil{}, Nt.Wd.adr{a}, adr.at(own9, s, a, s0, k, ou, [nn, v, ii], Ft.below(a, end, cap, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina))),
    go.get(own9, o, Rt.L(4n), Rt.Get(Me0.B(), Me0.Top.code()), m1, a, A.Sh.wd(t, b), Ast0.loc.exp(own9, s, 4n, Me0.Loc(o, m1), Nt.Wd.adr{a}, {==}), ina, ha,
      go.get(own9, o, Me0.B(), Me0.Top.code(), m2, b, Nt.Wd.num{u}, b.at(own9, s, Me0.Loc(o, m2), t, b, Ft.below(b, end, cap, l0), {==}), l1, top,
        top.at(own9, q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, t, ea, i, hw, args, lt, fit, dk, dj, len, at, (has, (fu, (l3, (sw, (hi, (ein, (fe, fsh))))))), fu, Ae.known(Nat.is_eq(u, a))))))

def blk.at(+own9: Ow.Own, +q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, x: A.Blk, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +head: Me0.Head(a, s0, k, ea, i), +has: A.Dir.has(ds, b, x), +sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b))) -> Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Write.code(), Nil{}):
  match x:
    case A.Blk{+u, +j, +es, +us}:
      +f = Nt.State.flat(s)
      +end = A.Flat.end(f)
      +cap = {args.cap(own9, s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
      +flat = {args.flat(own9, s, ds, max, ii, i, v, hw, args) : A.Flat.is(f, ds, max)}
      +rd = {Ag.flat.reads(ds, f, max, cap, flat) : Ag.Reads(ds, f)}
      +is0 = {Ag.dir.is(ds, f, max, b, A.Blk{u, j, es, us}, flat, has) : Al.Block.is(A.Blk{u, j, es, us}, b, Nt.Flat.ws(f), end)}
      %sh : Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, _, ea, i, hw), Me0.Write.code(), Nil{})
      head.at(own9, q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, u, ea, i, hw, args, head, Ag.reads.memory(ds, f, rd), Ast.block.of(f, ds, u, b, j, es, us, a, ea, has, at, rd, is0), is0, (%Equal.sym(A.Sh, u, t, sh) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(_, b)); word))
    case A.Gap{_}:
      K.none.some(List<&2, A.Row()>, Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Write.code(), Nil{}), ea, at)
    case A.Log{_, _}:
      K.none.some(List<&2, A.Row()>, Goal(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Me0.Write.code(), Nil{}), ea, at)

def write.run(+own9: Ow.Own, +q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(own9, s, ds, max, ii, i, v, hw), +head: Me0.Head(a, s0, k, ea, i), sees: A.Dir.sees(ds, a, t, ea)) ->
  Hp.Ex(Nt.Res, u => Sp.And(D0.Does(own9, Me0.Write.code(), q1, [Nt.Wd.arr{a, s0, k, ou}, nn, v, ii], s, fs, u), Out(own9, Me0.At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), u))):
  (+b, (+x, (+has, (+sh, at0)))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  +f = Nt.State.flat(s)
  +ws = Nt.Flat.ws(f)
  +cap = {args.cap(own9, s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +flat = {args.flat(own9, s, ds, max, ii, i, v, hw, args) : A.Flat.is(f, ds, max)}
  +rd = {Ag.flat.reads(ds, f, max, cap, flat) : Ag.Reads(ds, f)}
  +in = {Al.memory.in(ds, f, Ag.reads.memory(ds, f, rd)) : A.Dir.in(ds, ws)}
  blk.at(own9, q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, x, t, ea, i, hw, args, head, has, sh, at, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at))
