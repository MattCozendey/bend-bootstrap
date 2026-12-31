o=[];w=o.append
V=['i32','i64','f32','f64','v128','null','func','exn','extern']
w('''# A slice of a WASM machine keeps the bytes that are not safe to write
# ====================================================================
#
# LEMMA drive.live: a slice of a machine that runs, if it gives a reply, gives the machine of the same module, whose shared memory keeps them.
# The slice allocates, writes its input, runs, and with a mapped input writes zeros over it. Each part is a lemma here.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../../../shared/outcome.bend as Oc
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ./stores.bend as So
import ./writes.bend as Wr
import ./calls.bend as Ca
import ./input.bend as Ip

def MU() -> Data:
  Maybe<&2, U32>

# what a write leaves, and that its size is one that a memory can have
def keeps.both(-live: H.Live, m: So.MM(), m2: So.MM(), h: Kp.Keeps(live, m, m2)) -> Kp.Sized(m2) & Kp.Keeps(live, m, m2):
  match m m2:
    case None{} None{}:
      (Unit{}, Unit{})
    case Some{Mm.Wasm.Mem{+w, +p, _, +b}} Some{Mm.Wasm.Mem{+w2, +p2, _, +b2}}:
      ((+e, (+l, +c)), same) = h
      ((%e : Kp.Capped(Kp.Bits(_), p2); c), ((e, (l, c)), same))
    case None{} Some{+x}:
      Empty.absurd(Kp.Mem.sized(x) & Empty, h)
    case Some{_} None{}:
      (Unit{}, h)

# What a part of a slice gives
# ----------------------------

def Turn.to(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, t: Maybe<&2, W.Wasm.Turn>) -> Type:
  match t:
    case Some{W.Wasm.Turn.effect{_, W.Wasm.Instance{fx2, s2, _}, _}}:
      {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)
    case _:
      Unit

# a reply comes from a machine that runs
def Reply.to(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, r: Maybe<&2, H.Pulse<Wh.Wasm.Resident>>) -> Type:
  match r:
    case Some{H.Pulse.reply{Wh.Wasm.Resident.live{W.Wasm.Instance{fx2, s2, _}}, _}}:
      {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)
    case Some{H.Pulse.reply{Wh.Wasm.Resident.new{_, _}, _}}:
      Empty
    case Some{H.Pulse.reply{Wh.Wasm.Resident.closed{_}, _}}:
      Empty
    case _:
      Unit

def out.effect(r: W.Wasm.Outcome, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, -cs: Ca.Cs(), -left: Nat, h: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)) ->
  Turn.to(live, ix, fx, s, Some{W.Wasm.turn.out_effect(r, W.Wasm.Instance{fx2, s2, cs}, left)}):
  match r:
    case W.Wasm.Outcome.result{_}:
      h''')
for c in ['out_of_memory','out_of_stack','refused','no_result','unsupported','trap','not_done']: w(f'    case W.Wasm.Outcome.{c}{{}}:\n      Unit{{}}')
w('''
def out.halt(r: W.Wasm.Outcome, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store) -> Turn.to(live, ix, fx, s, Some{W.Wasm.turn.out_halt(r)}):
  match r:''')
for c in ['result{_}','out_of_memory{}','out_of_stack{}','refused{}','no_result{}','unsupported{}','trap{}','not_done{}']: w(f'    case W.Wasm.Outcome.{c}:\n      Unit{{}}')
INST='W.Wasm.Instance{fx2, s2, cs}'
w(f'''
def status(zero: Bool, one: Bool, two: Bool, three: Bool, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), -left: Nat, h: {{fx == fx2 : Ex.Wasm.Fixed}} & So.To(live, ix, s, s2)) ->
  Turn.to(live, ix, fx, s, Some{{W.Wasm.turn.status(zero, one, two, three, {INST}, left)}}):
  match zero one two three:
    case True{{}} _ _ _:
      out.halt(W.Wasm.run.output(W.Wasm.run.mem({INST})), live, ix, fx, s)
    case False{{}} True{{}} _ _:
      Unit{{}}
    case False{{}} False{{}} True{{}} _:
      Unit{{}}
    case False{{}} False{{}} False{{}} True{{}}:
      out.effect(W.Wasm.run.output(W.Wasm.run.mem({INST})), live, ix, fx, s, fx2, s2, cs, left, h)
    case False{{}} False{{}} False{{}} False{{}}:
      Unit{{}}

# the end of run, as a turn
def turn.ran(r: Maybe<&2, W.Wasm.Invoked>, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fuel: Nat, h: Ca.Ran.to(live, ix, fx, s, r)) ->
  Turn.to(live, ix, fx, s, Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, x => W.Wasm.turn.ran(x, fuel), r)):
  match r:
    case None{{}}:
      Unit{{}}
    case Some{{W.Wasm.Invoked.values{{Con{{Sx.Wasm.Value.i32{{+v}}, _}}, W.Wasm.Instance{{+fx2, +s2, +cs}}, +used}}}}:
      status(U32.is_eq(v, 0), U32.is_eq(v, 1), U32.is_eq(v, 2), U32.is_eq(v, 3), live, ix, fx, s, fx2, s2, cs, Nat.sub(fuel, used), h)''')
def rest(unit='Unit{}'):
    w('    case Some{W.Wasm.Invoked.values{Nil{}, W.Wasm.Instance{_, _, _}, _}}:\n      Unit{}')
    for v in V[1:]: w(f'    case Some{{W.Wasm.Invoked.values{{Con{{Sx.Wasm.Value.{v}{{_}}, _}}, W.Wasm.Instance{{_, _, _}}, _}}}}:\n      Unit{{}}')
    for c in ['trap{_}','exception{_}','out_of_stack{_}','not_done{}','unsupported{}']: w(f'    case Some{{W.Wasm.Invoked.{c}}}:\n      Unit{{}}')
rest()
w('''
# Alloc and run
# -------------

def ran.trans(r: Maybe<&2, W.Wasm.Invoked>, -live: H.Live, +ix: U32, -fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +s1: Ex.Wasm.Store, f: So.To(live, ix, s, s1), g: Ca.Ran.to(live, ix, fx, s1, r)) -> Ca.Ran.to(live, ix, fx, s, r):
  match r:
    case None{}:
      Unit{}
    case Some{W.Wasm.Invoked.values{_, W.Wasm.Instance{+fx2, +s2, _}, _}}:
      (e, h) = g
      (e, Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s1, ix), Ex.Wasm.Store.mem(s2, ix), f, h))''')
for c in ['trap{_}','exception{_}','out_of_stack{_}','not_done{}','unsupported{}']: w(f'    case Some{{W.Wasm.Invoked.{c}}}:\n      Unit{{}}')
FUN=lambda win,args,st:f'Wh.Wasm.function({win}, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, {args}, {st}, cs)'
WIN0='Wh.Wasm.Window{ix, False{}, 0n, 0n, live}'
AW=f'Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, y => Wh.Wasm.window(live, ix, 0, 0, y), m), {WIN0})'
w(f'''
def alloc.mem(m: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +n: U32, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {{Ex.Wasm.Store.mem(s, ix) == m : So.MM()}}) ->
  Ca.Ran.to(live, ix, fx, s, {FUN(AW,'[Sx.Wasm.Value.i32{n}]','s')}):
  match m:
    case None{{}}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{{n}}], s, cs, live, ix, False{{}}, 0n, 0n, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), None{{}}, h) : Wr.Wide(False{{}}, _); Unit{{}}))
    case Some{{Mm.Wasm.Mem{{+w, +p, +x, +b}}}}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{{n}}], s, cs, live, ix, w, U32.to_nat(0), Nat.add(U32.to_nat(0), U32.to_nat(0)), z,
        (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), Some{{Mm.Wasm.Mem{{w, p, x, b}}}}, h) : Wr.Wide(w, _); {{==}}))
''')
# as a function of the index
idx=lambda q:f'Maybe.default(&2, U32, {q}, 0)'
RM=lambda q,st:f'Maybe.bind(&2, U32, Mm.Wasm.Mem, {q}, k => Ex.Wasm.Store.mem({st}, k))'
AW2=lambda q:f'Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, y => Wh.Wasm.window(live, {idx(q)}, 0, 0, y), {RM(q,"s")}), Wh.Wasm.Window{{{idx(q)}, False{{}}, 0n, 0n, live}})'
w(f'''def alloc(x: Maybe<&2, Sx.Wasm.Externidx>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +n: U32, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) ->
  Ca.Ran.to(live, ix, fx, s, Wh.Wasm.alloc(live, x, fuel, W.Wasm.Instance{{fx, s, cs}}, n)):
  match x:
    case Some{{Sx.Wasm.Externidx.func{{+i}}}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{{ix}}, hx) : Ca.Ran.to(live, ix, fx, s, {FUN(AW2('_'),'[Sx.Wasm.Value.i32{n}]','s')})
      alloc.mem(Ex.Wasm.Store.mem(s, ix), live, ix, fx, s, cs, i, fuel, n, z, {{==}})
    case None{{}}:
      Unit{{}}''')
EXT=['table','memory','global','tag']
for e in EXT: w(f'    case Some{{Sx.Wasm.Externidx.{e}{{_}}}}:\n      Unit{{}}')
A2='[Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]'
PW=lambda q,y:f'Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, {q}, a, n, {y}), Wh.Wasm.window(live, {q}, 0, 0, {y}))'
Y='Mm.Wasm.Mem{w, p, x, b}'
w(f'''
# the store s1 has the memory with the input. mapped: the guard keeps the input, too
def run.mapped(mapped: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s1: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +a: U32, +n: U32, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +z: Kp.Sized(Ex.Wasm.Store.mem(s1, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s1, ix))) ->
  Ca.Ran.to(live, ix, fx, s1, {FUN(PW('ix',Y),A2,'s1')}):
  match mapped:
    case True{{}}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, {A2}, s1, cs, live, ix, w, U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(n)), z, wd)
    case False{{}}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, {A2}, s1, cs, live, ix, w, U32.to_nat(0), Nat.add(U32.to_nat(0), U32.to_nat(0)), z, wd)

def run.input(k: Kp.Sized(Ex.Wasm.Store.mem(S1, ix)) & So.To(live, ix, s, S1), PARAMS) ->
  Ca.Ran.to(live, ix, fx, s, {FUN(PW('ix',Y),A2,'S1')}):
  (+z, h) = k
  ran.trans({FUN(PW('ix',Y),A2,'S1')}, live, ix, fx, s, S1, h,
    run.mapped(mapped, live, ix, fx, S1, cs, i, fuel, a, n, w, p, x, b, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(S1, ix), Some{{{Y}}}, So.mem.same(s, ix, m0, {Y}, h0)) : Wr.Wide(w, _); {{==}})))
''')
S1=f'Ex.Wasm.Store.with_mem(s, ix, {Y})'
o[-1]=o[-1].replace('def run.input(k: Kp.Sized(Ex.Wasm.Store.mem(S1, ix)) & So.To(live, ix, s, S1), PARAMS)',
 'def run.input(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +m0: Mm.Wasm.Mem, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +h0: {Ex.Wasm.Store.mem(s, ix) == Some{m0} : So.MM()},\n  k: Kp.Sized(Ex.Wasm.Store.mem(S1, ix)) & So.To(live, ix, s, S1))').replace('S1',S1).replace(S1.lower(),'s1') if False else o[-1]
t=o[-1]; cut=t.index('def run.input(')
t2=t[cut:].replace('k: Kp.Sized(Ex.Wasm.Store.mem(S1, ix)) & So.To(live, ix, s, S1), PARAMS','+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +m0: Mm.Wasm.Mem, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +h0: {Ex.Wasm.Store.mem(s, ix) == Some{m0} : So.MM()},\n  k: Kp.Sized(Ex.Wasm.Store.mem(S1, ix)) & So.To(live, ix, s, S1)').replace('S1',S1)
o[-1]=t[:cut]+t2
WR=lambda m,q:f'Wh.Wasm.written(live, {m}, x0, fuel, W.Wasm.Instance{{fx, s, cs}}, a, n, mapped)'
G=lambda q,y:f'Turn.to(live, ix, fx, s, Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, r => W.Wasm.turn.ran(r, fuel), {FUN(PW(idx(q),y),A2,f"Ex.Wasm.Store.with_mem(s, {idx(q)}, {y})")}))'
w(f'''def written(m: So.MM(), x0: Maybe<&2, Sx.Wasm.Externidx>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +m0: Mm.Wasm.Mem, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h0: {{Ex.Wasm.Store.mem(s, ix) == Some{{m0}} : So.MM()}}, h: Kp.Made(live, m0, m)) -> Turn.to(live, ix, fx, s, {WR('m','')}):
  match m x0:
    case None{{}} _:
      Unit{{}}
    case Some{{{Y.replace('{w, p, x, b}','{+w, +p, +x, +b}')}}} Some{{Sx.Wasm.Externidx.func{{+i}}}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{{ix}}, hx) : {G('_',Y)}
      turn.ran({FUN(PW('ix',Y),A2,S1)}, live, ix, fx, s, fuel,
        run.input(live, ix, fx, s, cs, i, fuel, a, n, mapped, m0, w, p, x, b, h0,
          keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem({S1}, ix), So.with(live, ix, s, ix, m0, {Y}, z, h0, _ => h))))
    case Some{{Mm.Wasm.Mem{{_, _, _, _}}}} None{{}}:
      Unit{{}}''')
for e in EXT: w(f'    case Some{{Mm.Wasm.Mem{{_, _, _, _}}}} Some{{Sx.Wasm.Externidx.{e}{{_}}}}:\n      Unit{{}}')
XR='W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run())'
w(f'''
# the memory of the machine, with its input
def input.mem(m: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {{Ex.Wasm.Store.mem(s, ix) == m : So.MM()}},
  +hn: {{Ip.Len(xs) == U32.to_nat(n) : Nat}}, +hs: {{H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == True{{}} : Bool}}) -> Turn.to(live, ix, fx, s, Wh.Wasm.written(live, Wh.Wasm.project(m, a, n, xs), {XR}, fuel, W.Wasm.Instance{{fx, s, cs}}, a, n, mapped)):
  match m:
    case None{{}}:
      Unit{{}}
    case Some{{+m0}}:
      written(Wh.Wasm.project(Some{{m0}}, a, n, xs), {XR}, live, ix, fx, hx, s, cs, fuel, a, n, mapped, m0, z, h, Ip.project(live, m0, a, n, xs, (%h : Kp.Sized(_); z), hn, hs))

def watch.if(ok: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +hn: {{Ip.Len(xs) == U32.to_nat(n) : Nat}},
  +hs: {{H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == ok : Bool}}) ->
  Turn.to(live, ix, fx, s, Bool.pick(Maybe<&2, W.Wasm.Turn>, ok, Wh.Wasm.written(live, Wh.Wasm.project(W.Wasm.run.mem(W.Wasm.Instance{{fx, s, cs}}), a, n, xs), {XR}, fuel, W.Wasm.Instance{{fx, s, cs}}, a, n, mapped), None{{}})):
  match ok:
    case True{{}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{{ix}}, hx) : Turn.to(live, ix, fx, s, Wh.Wasm.written(live, Wh.Wasm.project({RM('_','s')}, a, n, xs), {XR}, fuel, W.Wasm.Instance{{fx, s, cs}}, a, n, mapped))
      input.mem(Ex.Wasm.Store.mem(s, ix), live, ix, fx, hx, s, cs, fuel, a, n, mapped, xs, z, {{==}}, hn, hs)
    case False{{}}:
      Unit{{}}

def watch(full: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +hn: {{Ip.Len(xs) == U32.to_nat(n) : Nat}}) ->
  Turn.to(live, ix, fx, s, Wh.Wasm.watch(live, mapped, full, W.Wasm.Instance{{fx, s, cs}}, fuel, a, n, xs)):
  match full:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      watch.if(H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), live, ix, fx, hx, s, cs, fuel, a, n, mapped, xs, z, hn, {{==}})
''')
open(__import__('sys').argv[1],'w',encoding='utf-8',newline='\n').write('\n'.join(o))
