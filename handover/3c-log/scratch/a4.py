import re
exec(open('SCRATCH/a2.py',encoding='utf8').read().split('# ---------------------------------------------------------------- laws.bend')[0])
S='WORKTREE/src/'; P0='SCRATCH/'
HID=open(P0+'hid.txt',encoding='utf8').read(); IMH=open(P0+'hid_im.txt',encoding='utf8').read()
IM='''import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/proofs/made.bend as Md
import ../impl.bend as En
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ./tab_laws.bend as Ta
'''
OBJ='Maybe<&2, Ob.Obj>'
wr('makes.bend','''# The engine: the objects of its programs are made
# ================================================
#
# Each object of a program comes from the functions of its home (Targets/shared/proofs/made.bend).
# So does each new object of the edits that give the program, and so does the start.

'''+IM+f'''
def side.made(m: Maybe<&2, Bk.Def>, +f: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, em: {{Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}}, e: {{La.Got.obj(Bd.Book, Wk.Got{{Bui.Known.made(m, Op.Fresh(f, ds), s), Op.Fresh.book(f, ds)}}) == Some{{o}} : {OBJ}}}) ->
  Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.def{{s, k}}, 0n):
  match m:
    case Some{{+d}}:
      %K.some.inj(Ob.Obj, Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d)), o, Equal.trans({OBJ}, Some{{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d))}}, La.Got.obj(Bd.Book, Wk.Got{{Some{{Bui.Known.out(Op.Fresh(f, ds), s, d)}}, Op.Fresh.book(f, ds)}}), Some{{o}},
        Equal.sym({OBJ}, La.Got.obj(Bd.Book, Wk.Got{{Some{{Bui.Known.out(Op.Fresh(f, ds), s, d)}}, Op.Fresh.book(f, ds)}}), Some{{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d))}}, Ta.got.of(Bd.Book, Some{{Bui.Known.out(Op.Fresh(f, ds), s, d)}}, Op.Fresh.book(f, ds))), e)) :
        Tu.Made(~Ob.Obj, ~Ob.Obj.of, _, Nt.Home.def{{s, k}}, 0n)
      Md.object.made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, f, ds, s, k, d, em)
    case None{{}}:
      K.none.some(Ob.Obj, Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.def{{s, k}}, 0n), o, e)

# FACT: an object that a compile of ds gives for a home is made for it
def object.made(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: Ob.Obj, e: {{La.Object(f, ds, h) == Some{{o}} : {OBJ}}}) -> Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, h, 0n):
  match h:
    case Nt.Home.def{{+s, +k}}:
      side.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), f, ds, s, k, o, {{==}}, e)
    case Nt.Home.rt{{}}:
      K.none.some(Ob.Obj, Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.rt{{}}, 0n), o, e)

def made.if(x: {OBJ}, +h: Nt.Home, +p: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, r: La.Reached(p, p, hs, ss, u, ds), e: {{G.Get(Ob.Obj, p, h) == x : {OBJ}}}) -> Tu.Made.if(~Ob.Obj, ~Ob.Obj.of, x, h):
  match x:
    case None{{}}:
      Unit{{}}
    case Some{{+o}}:
      object.made(u, ds, h, o, Po.home.made(h, o, p, hs, ss, u, ds, Po.reached.at(p, h, o, e, p, hs, ss, u, ds, r)))

# the home h after its edit, when no later one is of h
def now(+rest: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ig: G.Is(Ob.Obj, g), +h: Nt.Home, +x: {OBJ}, n: {{Tu.Edited(Ob.Obj, rest, h) == None{{}} : Maybe<&2, Be.Edit<Ob.Obj>>}}) ->
  {{G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, rest, G.Reg.put(Ob.Obj, g, h, x)), h) == x : {OBJ}}}:
  +g1 = G.Reg.put(Ob.Obj, g, h, x)
  Equal.trans({OBJ}, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, rest, g1), h), G.After(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h)), x, G.edits.get(Ob.Obj, rest, g1, h, G.put.is(Ob.Obj, x, g, h, ig)),
    Equal.trans({OBJ}, G.After(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h)), G.Get(Ob.Obj, g1, h), x, Tu.after.quiet(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h), n),
      Equal.trans({OBJ}, G.Get(Ob.Obj, g1, h), S.At(Ob.Obj, Hm.Home.cmp(h, h), x, G.Get(Ob.Obj, g, h)), x, G.get.put(Ob.Obj, x, g, h, h, ig),
        (%Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{{}}, O.home.refl(h)) : {{S.At(Ob.Obj, _, x, G.Get(Ob.Obj, g, h)) == x : {OBJ}}}; {{==}}))))

# FACT: fair edits that give the program p of the book ds have made objects
def makes(es: List<&2, Be.Edit<Ob.Obj>>, -f: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +ig: G.Is(Ob.Obj, g), fair: Tu.Fair(Ob.Obj, es, f), +p: G.Reg(Ob.Obj), +eq: {{G.Reg.edits(Ob.Obj, es, g) == p : G.Reg(Ob.Obj)}}, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, +r: La.Reached(p, p, hs, ss, u, ds)) ->
  Tu.Makes(~Ob.Obj, ~Ob.Obj.of, es):
  match es:
    case Nil{{}}:
      Unit{{}}
    case Con{{Be.Edit{{+h, +o, +x}}, +rest}}:
      (_, (_, (+n, more))) = fair
      (made.if(x, h, p, hs, ss, u, ds, r, (%eq : {{G.Get(Ob.Obj, _, h) == x : {OBJ}}}; now(rest, g, ig, h, x, n))),
        makes(rest, f, G.Reg.put(Ob.Obj, g, h, x), G.put.is(Ob.Obj, x, g, h, ig), more, p, eq, hs, ss, u, ds, r))

def reached(-g: G.Reg(Ob.Obj), -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(g, hs, ss, f, ds)) -> La.Reached(g, g, hs, ss, f, ds):
  (_, (_, (_, r))) = p
  r

# FACT: the runtime of a turn is that of the engine, with the functions that start the book ds
def own(+t: Tn.Turn(), +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, er: {{Tn.Turn.runtime(t) == La.Start(rt, f, ds) : Ob.Obj}}) -> Tu.Own(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, t, rt):
  (Bd.Start.funs(Op.Fresh(f, ds)), (er, Md.start.named(Op.Fresh(f, ds))))
''')
# ---------------------------------------------------------------- turn_compile.bend
t=rd('turn_compile.bend')
for n in('reached','none.linked','new.good','fresh.of','fresh'): t=cut(t,n)
t=t.rstrip()+'''

# the start is no part of the empty program
def none.same(+rt: Ob.Obj, +r0: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, er: {rt == La.Start(r0, f, ds) : Ob.Obj}) -> {En.Link.none(rt) == En.Link.none(r0) : Lk.Linked}:
  %Equal.sym(Ob.Obj, rt, La.Start(r0, f, ds), er) : {En.Link.none(_) == En.Link.none(r0) : Lk.Linked}
  Fa.none.start(r0, Bd.Start.funs(Op.Fresh(f, ds)))

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(w: Wk.Walk<En.Engine, Ob.Obj>, +l: Lk.Linked, +n: Op.Seed<Ob.Obj>, +el: {l == En.Link.none(Op.Seed.runtime(Ob.Obj, n)) : Lk.Linked}, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj},
  +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h), q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(La.Compiled.walked(w, l, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match w:
    case Wk.Walk{_, +hs, +k, +xs, +st}:
      (+as, (+e, (+fair, (+prog, +had)))) = q
      +es = Be.Edits.new(Ob.Obj, xs, hs, Nil{})
      +us = En.Engine.users(st)
      +t = {Tu.Turn{rt, es, us, Nil{}} : Tn.Turn()}
      +g = Op.asks(Ob.Obj, Lk.Linked, as, c)
      +u = G.Reg.edits(Ob.Obj, es, Nil{})
      +ss = Ob.Obj.homes(rt, Nil{})
      +r = {Mk.reached(u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, prog) : La.Reached(u, u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds)}
      Of.ends(En.Link.step(l, rt, es, us, Nil{}), n, h, ds, ts, g, Nil{}, t, hs, k, ss, st,
        Equal.cong(Lk.Linked, Be.LinkOut<Lk.Linked, Lk.Patch>, x => En.Link.step(x, rt, es, us, Nil{}), l, En.Link.none(Op.Seed.runtime(Ob.Obj, n)), el), {==}, e,
        Equal.trans(List<&2, Bk.Def>, Op.book(Ob.Obj, Lk.Linked, Op.asks(Ob.Obj, Lk.Linked, as, c)), Op.book(Ob.Obj, Lk.Linked, c), Op.book(Ob.Obj, Lk.Linked, h), Op.asks.book(Ob.Obj, Lk.Linked, as, c), eb), Unit{}, er, asks.more(Ob.Obj, Lk.Linked, as, c, h, ec),
        +l1 => +os => ((fair, (Mk.makes(es, Nil{}, Nil{}, Unit{}, fair, u, {==}, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, r), Mk.own(t, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, er))), (Unit{}, (({==}, (Unit{}, Unit{})), (prog,
          Nw.stay(u, u, hs, ss, n, g, ds, asks.same(Ob.Obj, Lk.Linked, as, c, ds, same), l1, k, os, r, r, had))))))

def fresh(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h)) ->
  La.Ends(La.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), En.Link.none(rt), n, none.same(rt, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, er), h, c, ds, same, ts, rt, er, eb, ec, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
'''
for path,al in(('./makes.bend','Mk'),('./facts.bend','Fa'),('../../../Targets/shared/proofs/turns.bend','Tu'),('../../../Targets/shared/backend.bend','Be')): t=imp(t,path,al)
wr('turn_compile.bend',t)
wr('facts.bend','''# The engine: what it takes from the WASM target
# ==============================================

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../impl.bend as En

# FACT: the start is no part of the empty program
def none.start(rt: Ob.Obj, -fs: List<&2, Nt.Fun>) -> {En.Link.none(Lk.Runtime.with(rt, fs)) == En.Link.none(rt) : Lk.Linked}:
  {==}
''')
# ---------------------------------------------------------------- turn_next.bend
t=rd('turn_next.bend')
for n in('kept.linked','kept.right','tested.of','tested.good'): t=cut(t,n)
t=t.replace('Tn.Used(','Tt.Used(')
RT='Op.Seed.runtime(Ob.Obj, n)'
new='''# what the last program la of the engine says of the next turn, whose homes the engine st has
def next.told(+t: Tn.Turn(), +us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, +n: Op.Seed<Ob.Obj>, +x: Tn.Turn(), kept: La.Kept.in(Con{t, us}, la, st, Op.Seed.runtime(Ob.Obj, n)), eo: {Tu.Turn.odd(Ob.Obj, Ob.Obj, x) == En.Last.odd(la) : List<&2, Nt.Home>}, ud: Tt.Used(Tn.Turns.homes(Con{x, Con{t, us}}), Tn.Turn.users(x))) ->
  Tt.Told(Con{x, Con{t, us}}, Op.Seed.runtime(Ob.Obj, n)):
  (_, (_, (told, (odd, _)))) = kept
  (Equal.trans(List<&2, Nt.Home>, Tu.Turn.odd(Ob.Obj, Ob.Obj, x), En.Last.odd(la), Tt.Odd(Con{t, us}, Op.Seed.runtime(Ob.Obj, n)), eo, odd), (ud, told))

def kept.linked(-t: Tn.Turn(), -us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, -rt: Ob.Obj, q: La.Kept.in(Con{t, us}, la, st, rt)) -> {En.Last.linked(la) == Tt.Linked(Con{t, us}, rt) : Lk.Linked}:
  (r, _) = q
  r

def kept.right(-t: Tn.Turn(), -us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, -rt: Ob.Obj, q: La.Kept.in(Con{t, us}, la, st, rt)) -> Tt.Right(Con{t, us}, rt):
  (_, (r, _)) = q
  r

# what turn_of.bend asks of a program that passed the test. es: its edits, x: its turn
def tested.good(+es: List<&2, Be.Edit<Ob.Obj>>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +la: Ec.Last<Ob.Obj, Lk.Linked>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +k: Nat, +l: Lk.Linked, +os: List<&2, Nt.Home>, +kept: La.Kept.in(Con{t, us}, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n)),
  q: K.P2(Tu.Fair(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), K.P2(La.Program(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds), La.Stay(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), Ec.Last{l, hs, k, Ob.Obj.homes(rt, Nil{}), os, Ec.Picked.empty()}, Op.run(g, n))))) ->
  Of.Good(n, ds, Op.run(g, n), Tu.Turn{rt, es, En.Engine.users(Op.run(g, n)), En.Last.odd(la)}, Con{t, us}, hs, k, l, os):
  (+fair, (+prog, +stay)) = q
  +x = {Tu.Turn{rt, es, En.Engine.users(Op.run(g, n)), En.Last.odd(la)} : Tn.Turn()}
  +was = Tn.Turns.homes(Con{t, us})
  +now = G.Reg.edits(Ob.Obj, es, was)
  +ss = Ob.Obj.homes(rt, Nil{})
  +f = Op.Seed.fuel(Ob.Obj, n)
  ((fair, (Mk.makes(es, was, was, Te.turns.is(Con{t, us}), fair, now, {==}, hs, ss, f, ds, Mk.reached(now, hs, ss, f, ds, prog)), Mk.own(x, Op.Seed.runtime(Ob.Obj, n), f, ds, er))), (kept.right(t, us, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n), kept),
    (next.told(t, us, la, Op.run(h, n), n, x, kept, {==}, used(now, n, g, l, hs, k, ss, os, stay)), (prog, stay))))

'''
m=getdef(t,'none.rank'); t=t[:m.start()]+new+t[m.start():]
o=getdef(t,'tested')[0]; i=o.index('      +os = En.Edits.odd('); j=o.index('    case False{}:')
n2=o[:i]+'''      +ss = Ob.Obj.homes(rt, Nil{})
      +ts = {Con{t, us} : Tn.Turns()}
      +ws = En.Engine.users(Op.run(g, n))
      Of.ends(En.Link.step(En.Last.linked(la), rt, es, ws, En.Last.odd(la)), n, h, ds, ts, g, ts, Tu.Turn{rt, es, ws, En.Last.odd(la)}, hs, k, ss, Op.run(g, n),
        Equal.cong(Lk.Linked, Be.LinkOut<Lk.Linked, Lk.Patch>, x => En.Link.step(x, rt, es, ws, En.Last.odd(la)), En.Last.linked(la), Tt.Linked(ts, Op.Seed.runtime(Ob.Obj, n)), kept.linked(t, us, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n), kept)),
        {==}, {==}, Op.asks.book(Ob.Obj, Lk.Linked, as, h), {==}, er, (as, {==}),
        +l => +os => tested.good(es, hs, la, n, h, g, ds, t, us, rt, er, k, l, os, kept, La.a_tested_program(n, h, ds, same, t, us, kept, as, js, ps, ss, fine, l, k, os)))
'''+o[j:]
t=t.replace(o,n2)
for path,al in(('./makes.bend','Mk'),('./told.bend','Tt'),('./prog_test.bend','Te'),('../../../Targets/shared/proofs/turns.bend','Tu'),('../../../Targets/shared/backend.bend','Be')): t=imp(t,path,al)
wr('turn_next.bend',t)
