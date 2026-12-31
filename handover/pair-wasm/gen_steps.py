o=[]
w=o.append
V=['i32','i64','f32','f64','v128','null','func','exn','extern']
val=lambda c,v='_':f'Sx.Wasm.Value.{c}{{{v}}}'
MS='{Ex.Wasm.Store.mem(s, x) == Some{m} : So.MM()}'
w('''# One step of a WASM machine and the shared memory
# ================================================
#
# If Wasm.access of the pair lets the next instruction run, the step changes no byte of the shared memory that is not safe to write, and the memory does not get shorter.
# This speaks of Wasm.step itself, so an instruction that writes and is not in the list of Wasm.access would make it false.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/grow.bend as Gr
import ../../shared/proofs/host.bend as Ho
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/shared/num/simd.bend as Sm
import ../shared/exec.bend as Ex
import ../host.bend as Wh
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr

# Loads
# -----

def Peek.bytes(-A: Data, r: Ex.Wasm.Peek<A>) -> Mm.Wasm.Bytes():
  match r:
    case Ex.Wasm.Peek{_, m}:
      m

def value.bytes(r: Ex.Wasm.Peek<Word(8n)>) -> {Peek.bytes(U32, Ex.Wasm.peek.value(r)) == Peek.bytes(Word(8n), r) : Mm.Wasm.Bytes()}:
  match r:
    case Ex.Wasm.Peek{_, _}:
      {==}

# a read gives the bytes back as they were
def load.of.nat(wide: Bool, +b: Mm.Wasm.Bytes(), +a: Nat) -> {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, U.U(a))) == b : Mm.Wasm.Bytes()}:
  match wide:
    case True{}:
      Equal.cong(Ex.Wasm.Peek<U32>, Mm.Wasm.Bytes(), r => Peek.bytes(U32, r), Ex.Wasm.read32(b, U.U(a)), Ho.Seen32(Ho.Quad(Ho.At(a, b), Ho.At(1n+a, b), Ho.At(2n+a, b), Ho.At(3n+a, b)), b), Ho.read32.of(a, b))
    case False{}:
      Equal.trans(Mm.Wasm.Bytes(), Peek.bytes(U32, Ex.Wasm.peek.value(Ex.Wasm.read8(b, U.U(a)))), Peek.bytes(Word(8n), Ex.Wasm.read8(b, U.U(a))), b, value.bytes(Ex.Wasm.read8(b, U.U(a))),
        Equal.cong(Ex.Wasm.Peek<Word(8n)>, Mm.Wasm.Bytes(), r => Peek.bytes(Word(8n), r), Ex.Wasm.read8(b, U.U(a)), Ho.Seen(Ho.At(a, b), b), Ho.read8(a, b)))

def load.of(+wide: Bool, +b: Mm.Wasm.Bytes(), +a: U32) -> {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, a)) == b : Mm.Wasm.Bytes()}:
  %Nt.from.to(a) : {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, _)) == b : Mm.Wasm.Bytes()}
  load.of.nat(wide, b, U32.to_nat(a))

def load32.peeked(r: Ex.Wasm.Peek<U32>, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +e: {Peek.bytes(U32, r) == b : Mm.Wasm.Bytes()}) -> So.To.plain(live, ix, s, Ex.Wasm.load32.peeked(r, x, p, x2, stack, s)):
  match r:
    case Ex.Wasm.Peek{+v, +c}:
      So.with(live, ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, c}, z, h,
        +i => (%Equal.sym(Mm.Wasm.Bytes(), c, b, e) : Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, _});
          Kp.kept.refl(live, Mm.Wasm.Mem{False{}, p, x2, b}, So.sized.at(ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, z, h, i))))

def load32.loaded(ok: Bool, +wide: Bool, +ea: U32, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}) -> So.To.plain(live, ix, s, Ex.Wasm.load32.loaded(ok, wide, ea, x, p, x2, b, stack, s)):
  match ok:
    case True{}:
      load32.peeked(Ex.Wasm.load.of(wide, b, ea), live, ix, s, x, p, x2, b, stack, z, h, load.of(wide, b, ea))
    case False{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
''')
# load.int
P='{Plain.mems(X) == Ex.Wasm.Store.mems(s) : St.MS()}'
def PE(t): return '{St.Plain.mems(%s) == Ex.Wasm.Store.mems(s) : St.MS()}'%t
w('def load.int(+t: Sx.Wasm.Numtype, +k: Nat, +sx: Bool, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +stack: Wr.Vs(), +s: Ex.Wasm.Store) -> '+PE('Ex.Wasm.load.int(t, k, sx, m, a, c, stack, s)')+':')
w('  match t k:')
def ld(n,f): return f'      St.loaded({n}n, Mm.Wasm.Mem.load({n//8}n, m, a, c), w => {f}, stack, s)'
hit={('i32',8):ld(8,'Sx.Wasm.Value.i32{U32{Sd.Word.extend(8n, 24n, sx, w)}}'),('i32',16):ld(16,'Sx.Wasm.Value.i32{U32{Sd.Word.extend(16n, 16n, sx, w)}}'),
('i64',8):ld(8,'Sx.Wasm.Value.i64{Sd.Word.extend(8n, 56n, sx, w)}'),('i64',16):ld(16,'Sx.Wasm.Value.i64{Sd.Word.extend(16n, 48n, sx, w)}'),('i64',32):ld(32,'Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, sx, w)}')}
for t,top in [('i32',17),('i64',33)]:
    for k in range(top):
        w(f'    case Sx.Wasm.Numtype.{t}{{}} {k}n:'); w(hit.get((t,k),'      {==}'))
    w(f'    case Sx.Wasm.Numtype.{t}{{}} {top}n+_:'); w('      {==}')
for t in ['f32','f64']:
    w(f'    case Sx.Wasm.Numtype.{t}{{}} _:'); w('      {==}')
w('')
w('def load.at(+t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +stack: Wr.Vs(), +s: Ex.Wasm.Store) -> '+PE('Ex.Wasm.load.at(Some{m}, t, pack, a, c, stack, s)')+':')
w('  match t pack:')
for t,n,f in [('i32',32,'Sx.Wasm.Value.i32{U32{w}}'),('i64',64,'Sx.Wasm.Value.i64{w}'),('f32',32,'Sx.Wasm.Value.f32{w}'),('f64',64,'Sx.Wasm.Value.f64{w}')]:
    w(f'    case Sx.Wasm.Numtype.{t}{{}} None{{}}:'); w(ld(n,f))
    w(f'    case Sx.Wasm.Numtype.{t}{{}} Some{{Sx.Wasm.Pack{{+k, +sx}}}}:'); w(f'      load.int(Sx.Wasm.Numtype.{t}{{}}, k, sx, m, a, c, stack, s)')
w('')
CTX='+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32'
Z='+z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))'
w(f'''# a step that leaves the memories as they were
def still(p: Ex.Wasm.Plain, -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, {Z}, e: {{St.Plain.mems(p) == Ex.Wasm.Store.mems(s) : St.MS()}}) -> So.To.plain(live, ix, s, p):
  So.to.same(live, ix, s, St.Plain.store(p), z, e)
''')
M='Mm.Wasm.Mem{False{}, p, x2, b}'
w(f'def load.by(k: Nat, a: Sx.Wasm.Value, {CTX}, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +c: Word(64n), +stack: Wr.Vs(), {Z},')
w(f'  +h: {{Ex.Wasm.Store.mem(s, x) == Some{{{M}}} : So.MM()}}) -> So.To.plain(live, ix, s, Ex.Wasm.load.by(k, a, {M}, x, t, pack, c, stack, s)):')
w('  match k a:')
def at(a): return f'      still(Ex.Wasm.load.at(Some{{{M}}}, t, pack, Ex.Wasm.addr({a}), c, stack, s), live, ix, s, z, load.at(t, pack, {M}, Ex.Wasm.addr({a}), c, stack, s))'
for k in range(5):
    if k in (1,4):
        w(f'    case {k}n Sx.Wasm.Value.i32{{+av}}:'); w(f'      load32.loaded(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), {k}), {"True" if k==4 else "False"}{{}}, U32.add(av, Ex.Wasm.u32(c)), live, ix, s, x, p, x2, b, stack, z, h)')
        for v in V[1:]:
            w(f'    case {k}n {val(v,"+av")}:'); w(at(val(v,'av')))
    else:
        w(f'    case {k}n +av:'); w(at('av'))
w('    case 5n+_ +av:'); w(at('av'))
w('')
w(f'''def load.mem(m: So.MM(), {CTX}, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), {Z}, +h: {{Ex.Wasm.Store.mem(s, x) == m : So.MM()}}) ->
  So.To.plain(live, ix, s, Ex.Wasm.load.mem(m, x, t, pack, a, c, stack, s)):
  match m:
    case None{{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{{Mm.Wasm.Mem{{True{{}}, +p, +x2, +b}}}}:
      still(Ex.Wasm.load.at(Some{{Mm.Wasm.Mem{{True{{}}, p, x2, b}}}}, t, pack, Ex.Wasm.addr(a), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{{True{{}}, p, x2, b}}, Ex.Wasm.addr(a), c, stack, s))
    case Some{{Mm.Wasm.Mem{{False{{}}, +p, +x2, +b}}}}:
      load.by(Ex.Wasm.load.kind(t, pack), a, live, ix, s, x, p, x2, b, t, pack, c, stack, z, h)

def exec.load(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), {Z}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.load(t, pack, ma, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{{+x, _, +c}} Con{{+a, +rest}}:
      load.mem(Ex.Wasm.Store.mem(s, x), live, ix, s, x, t, pack, a, c, rest, z, {{==}})
    case Sx.Wasm.Memarg{{_, _, _}} Nil{{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
''')

# ---------- stores
S='+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32'
A='live, ix, w, lo, hi, s, x'
win=lambda q:'Wh.Wasm.Window{ix, %s, lo, hi, live}'%q
WD='+wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix))'
REFL='      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)'
def G(a,kd,n): return '{Wh.Wasm.allows(%s, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(%s)), Wh.Wasm.offset(%s, %s, %s, c)), %s) == True{} : Bool}'%(win('w'),a,win('w'),a,kd,n)
w('# Stores\n# ------\n')
w('# the bytes that the guard asked for are safe. w2 is the address width of the memory, and t the offset that it adds')
w(f"""def safe.at({S}, +w2: Bool, +a: Sx.Wasm.Value, +k: Nat, +c: Word(64n), +n: Nat, +t: Nat, +ew: {{w == w2 : Bool}}, +g: {G('a','k','n')},
  +eo: {{Wh.Wasm.offset({win('w2')}, a, k, c) == t : Nat}}, +i: {{U32.is_eq(ix, x) == True{{}} : Bool}}) -> {{H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), t), n) == True{{}} : Bool}}:
  %eo : {{H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), _), n) == True{{}} : Bool}}
  %ew : {{H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{{ix, _, lo, hi, live}}, a, k, c)), n) == True{{}} : Bool}}
  Wr.allowed(ix, w, lo, hi, live, x, Nat.add(N.to(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset({win('w')}, a, k, c)), n, g, i)
""")
w(f"def offset.zero(+live: H.Live, +ix: U32, w: Bool, +lo: Nat, +hi: Nat, a: Sx.Wasm.Value, +c: Word(64n)) -> {{Wh.Wasm.offset({win('w')}, a, 0n, c) == N.to(64n, c) : Nat}}:")
w('  match w a:')
for v in V: w(f'    case False{{}} {val(v)}:'); w('      {==}')
w('    case True{} _:'); w('      {==}'); w('')
MW='Mm.Wasm.Mem{w2, p, x2, b}'
w(f"""# a store that the memory model runs
def store.full({S}, +w2: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), {Z},
  +h: {{Ex.Wasm.Store.mem(s, x) == Some{{{MW}}} : So.MM()}}, {WD}, +g: {G('a','Ex.Wasm.store.kind(bits, v)','Wh.Wasm.width(bits, v)')},
  +eo: {{Wh.Wasm.offset({win('w2')}, a, Ex.Wasm.store.kind(bits, v), c) == N.to(64n, c) : Nat}}) -> So.To.plain(live, ix, s, Ex.Wasm.store.at(bits, v, Some{{{MW}}}, x, Ex.Wasm.addr(a), c, stack, s)):
  Wr.store.at(bits, v, live, ix, s, x, {MW}, Ex.Wasm.addr(a), c, stack, z, h,
    +i => safe.at({A}, w2, a, Ex.Wasm.store.kind(bits, v), c, Wh.Wasm.width(bits, v), N.to(64n, c), Wr.wide.at(w, ix, s, x, {MW}, wd, h, i), g, eo, i))

# a store that the 32-bit executor runs, of 4 bytes or of 1
def store.short({S}, +wide: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +av: U32, +c: Word(64n), +vv: U32, +stack: Wr.Vs(), {Z},
  +h: {{Ex.Wasm.Store.mem(s, x) == Some{{{M}}} : So.MM()}}, {WD}, +g: {G('Sx.Wasm.Value.i32{av}','1n','Wr.Count(wide)')}) ->
  So.To.plain(live, ix, s, Ex.Wasm.store32.stored(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), Wr.Bytes4(wide)), wide, U32.add(av, Ex.Wasm.u32(c)), vv, x, p, x2, b, stack, s)):
  Wr.store32.if(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), Wr.Bytes4(wide)), wide, live, ix, s, x, p, x2, b, av, Ex.Wasm.u32(c), vv, stack, z, h, {{==}},
    +i => (%Wr.addr.u32(av) : {{H.Live.safe(live, Nat.add(_, U32.to_nat(Ex.Wasm.u32(c))), Wr.Count(wide)) == True{{}} : Bool}};
      safe.at({A}, False{{}}, Sx.Wasm.Value.i32{{av}}, 1n, c, Wr.Count(wide), U32.to_nat(Ex.Wasm.u32(c)), Wr.wide.at(w, ix, s, x, {M}, wd, h, i), g, {{==}}, i)))

# the guard looks only at whether the kind is 0
def offset.kind(+live: H.Live, +ix: U32, w: Bool, +lo: Nat, +hi: Nat, +av: U32, +k: Nat, +c: Word(64n)) -> {{Wh.Wasm.offset({win('w')}, Sx.Wasm.Value.i32{{av}}, 1n+k, c) == Wh.Wasm.offset({win('w')}, Sx.Wasm.Value.i32{{av}}, 1n, c) : Nat}}:
  match w:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}
""")
w(f"def store.narrow(bits: Maybe<&2, Nat>, v: Sx.Wasm.Value, a: Sx.Wasm.Value, {S}, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +c: Word(64n), +stack: Wr.Vs(), {Z},")
w(f"  +h: {{Ex.Wasm.Store.mem(s, x) == Some{{{M}}} : So.MM()}}, {WD}, +g: {G('a','Ex.Wasm.store.kind(bits, v)','Wh.Wasm.width(bits, v)')}) ->")
w(f"  So.To.plain(live, ix, s, Ex.Wasm.store.by(Ex.Wasm.store.kind(bits, v), v, a, {M}, x, bits, c, stack, s)):")
w('  match bits v a:')
def full(bits,v,a,eo): return f'      store.full({A}, False{{}}, p, x2, b, {bits}, {v}, {a}, c, stack, z, h, wd, g, {eo})'
oz=lambda a:f'offset.zero(live, ix, False{{}}, lo, hi, {a}, c)'
for bits,wide,kd in [('None{}','True{}',3),('Some{8n}','False{}',0)]:
    w(f'    case {bits} {val("i32","+vv")} {val("i32","+av")}:')
    if kd: w(f"      store.short({A}, {wide}, p, x2, b, av, c, vv, stack, z, h, wd, (%offset.kind(live, ix, w, lo, hi, av, {kd}n, c) : {{Wh.Wasm.allows({win('w')}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(Sx.Wasm.Value.i32{{av}})), _), 4n) == True{{}} : Bool}}; g))")
    else: w(f'      store.short({A}, {wide}, p, x2, b, av, c, vv, stack, z, h, wd, g)')
    for av in V[1:]:
        w(f'    case {bits} {val("i32","+vv")} {val(av,"+av")}:'); w(full(bits,val('i32','vv'),val(av,'av'),'{==}'))
    for vv in V[1:]:
        w(f'    case {bits} {val(vv,"+vv")} +a2:'); w(full(bits,val(vv,'vv'),'a2',oz('a2')))
for k in list(range(8)): w(f'    case Some{{{k}n}} +v2 +a2:'); w(full(f'Some{{{k}n}}','v2','a2',oz('a2')))
w('    case Some{9n++k} +v2 +a2:'); w(full('Some{9n+k}','v2','a2',oz('a2'))); w('')
w(f"""def store.mem(m: So.MM(), {S}, +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), {Z}, +h: {{Ex.Wasm.Store.mem(s, x) == m : So.MM()}}, {WD},
  +g: {G('a','Ex.Wasm.store.kind(bits, v)','Wh.Wasm.width(bits, v)')}) -> So.To.plain(live, ix, s, Ex.Wasm.store.mem(m, x, bits, v, a, c, stack, s)):
  match m:
    case None{{}}:
{REFL}
    case Some{{Mm.Wasm.Mem{{True{{}}, +p, +x2, +b}}}}:
      store.full({A}, True{{}}, p, x2, b, bits, v, a, c, stack, z, h, wd, g, {{==}})
    case Some{{Mm.Wasm.Mem{{False{{}}, +p, +x2, +b}}}}:
      store.narrow(bits, v, a, {A}, p, x2, b, c, stack, z, h, wd, g)
""")
S0=S.replace(', +x: U32',''); A0='live, ix, w, lo, hi, s'
def GS(bits): return '+g: {Wh.Wasm.store(%s, ma, %s, stack) == True{} : Bool}'%(win('w'),bits)
w(f"""def exec.store({S0}, +bits: Maybe<&2, Nat>, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), {Z}, {WD}, {GS('bits')}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.store(bits, ma, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{{+x, _, +c}} Con{{+v, Con{{+a, +rest}}}}:
      store.mem(Ex.Wasm.Store.mem(s, x), {A}, bits, v, a, c, rest, z, {{==}}, wd, g)
    case Sx.Wasm.Memarg{{_, _, _}} Nil{{}}:
{REFL}
    case Sx.Wasm.Memarg{{_, _, _}} Con{{_, Nil{{}}}}:
{REFL}
""")
BIND=lambda f:f'Ex.Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => {f}), x, stack, s)'
def vec(name,extra,extraA,fn,bits,n,made):
    w(f"""def {name}.of(m: So.MM(), {S}{extra}, +a: Sx.Wasm.Value, +c: Word(64n), +v: Word(128n), +stack: Wr.Vs(), {Z}, +h: {{Ex.Wasm.Store.mem(s, x) == m : So.MM()}}, {WD},
  +g: {G('a','0n',n)}) -> So.To.plain(live, ix, s, {BIND(fn('y','Ex.Wasm.addr(a)'))}):
  match m:
    case None{{}}:
{REFL}
    case Some{{Mm.Wasm.Mem{{+w2, +p, +x2, +b}}}}:
      So.stored({fn(MW,'Ex.Wasm.addr(a)')}, live, ix, s, x, {MW}, stack, z, h,
        +i => {made}So.sized.at(ix, s, x, {MW}, z, h, i), safe.at({A}, w2, a, 0n, c, {n}, N.to(64n, c), Wr.wide.at(w, ix, s, x, {MW}, wd, h, i), g, offset.zero(live, ix, w2, lo, hi, a, c), i)))
""")
def vexec(name,ex,pre,preA,bits,call,gg):
    w(f"def {name}({S0}{pre}, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), {Z}, {WD}, {GS(bits)}) -> So.To.plain(live, ix, s, {ex}):")
    w('  match ma stack:')
    w(f"    case Sx.Wasm.Memarg{{+x, _, +c}} Con{{Sx.Wasm.Value.v128{{+v}}, Con{{+a, +rest}}}}:"); w(call)
    w(f"    case Sx.Wasm.Memarg{{_, _, _}} Con{{Sx.Wasm.Value.v128{{_}}, Nil{{}}}}:"); w(REFL)
    for v in V:
        if v!='v128': w(f"    case Sx.Wasm.Memarg{{_, _, _}} Con{{{val(v)}, _}}:"); w(REFL)
    w("    case Sx.Wasm.Memarg{_, _, _} Nil{}:"); w(REFL); w('')
vec('vstore','','',lambda m,a:f'Mm.Wasm.Mem.store(16n, {m}, {a}, c, v)','None{}','16n',f'So.store(16n, live, {MW}, Ex.Wasm.addr(a), c, v, {{==}}, ')
vexec('exec.vstore','Ex.Wasm.exec.vstore(ma, stack, s)','','','None{}',f'      vstore.of(Ex.Wasm.Store.mem(s, x), {A}, a, c, v, rest, z, {{==}}, wd, g)','g')
LW='Wh.Wasm.width(Some{k}, Sx.Wasm.Value.v128{v})'
w(f"def lane.made(k: Nat, +live: H.Live, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +j: Nat, +v: Word(128n), +hp: Kp.Mem.sized(m), +hs: {{H.Live.safe(live, Nat.add(N.to(64n, a), N.to(64n, c)), {LW}) == True{{}} : Bool}}) -> Kp.Made(live, m, Ex.Wasm.vstore_lane.of(k, m, a, c, j, v)):")
w('  match k:')
for k in range(33):
    n,l,q={8:(1,16,8),16:(2,8,16),32:(4,4,32)}.get(k,(8,2,64))
    w(f'    case {k}n:'); w(f'      So.store({n}n, live, m, a, c, Sm.V128.extract_lane({l}n, {q}n, v, j), {{==}}, hp, hs)')
w('    case 33n+_:'); w('      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)'); w('')
w("def lane.kind(k: Nat, +v: Word(128n)) -> {Ex.Wasm.store.kind(Some{k}, Sx.Wasm.Value.v128{v}) == 0n : Nat}:\n  match k:")
for k in range(9): w(f'    case {k}n:'); w('      {==}')
w('    case 9n+_:'); w('      {==}'); w('')
vec('vstore_lane',', +k: Nat, +j: Nat','',lambda m,a:f'Ex.Wasm.vstore_lane.of(k, {m}, {a}, c, j, v)','Some{k}',LW,f'lane.made(k, live, {MW}, Ex.Wasm.addr(a), c, j, v, ')
vexec('exec.vstore_lane','Ex.Wasm.exec.vstore_lane(k, ma, j, stack, s)',', +k: Nat, +j: Nat','','Some{k}',
 f"      vstore_lane.of(Ex.Wasm.Store.mem(s, x), {A}, k, j, a, c, v, rest, z, {{==}}, wd,\n        (%lane.kind(k, v) : {{Wh.Wasm.allows({win('w')}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset({win('w')}, a, _, c)), {LW}) == True{{}} : Bool}}; g))",'g')
# ---------- bulk
GB='+g: {Wh.Wasm.bulk(%s, x, stack) == True{} : Bool}'%win('w')
SAFE=lambda d,n:f'+i => Wr.allowed(ix, w, lo, hi, live, x, N.to(64n, Ex.Wasm.addr({d})), N.to(64n, Ex.Wasm.addr({n})), g, i)'
w('# The bulk writes\n# ---------------\n')
w(f"def exec.memory_fill({S}, stack: Wr.Vs(), {Z}, {GB}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_fill(x, stack, s)):\n  match stack:")
w(f"    case Con{{+n, Con{{Sx.Wasm.Value.i32{{U32{{+b}}}}, Con{{+d, +rest}}}}}}:\n      Wr.fill.of(Ex.Wasm.Store.mem(s, x), live, ix, s, x, Ex.Wasm.addr(d), Sd.Word.low(8n, 24n, b), Ex.Wasm.addr(n), rest, z, {{==}}, {SAFE('d','n')})")
w("    case Nil{}:"); w(REFL); w("    case Con{_, Nil{}}:"); w(REFL); w("    case Con{_, Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}}:"); w(REFL)
for v in V[1:]: w(f"    case Con{{_, Con{{{val(v)}, _}}}}:"); w(REFL)
w('')
w(f"def exec.memory_copy({S}, +y: U32, stack: Wr.Vs(), {Z}, {GB}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_copy(x, y, stack, s)):\n  match stack:")
w(f"    case Con{{+n, Con{{+c, Con{{+d, +rest}}}}}}:\n      Wr.copy.of(Ex.Wasm.Store.mem(s, x), Ex.Wasm.Store.mem(s, y), live, ix, s, x, Ex.Wasm.addr(d), Ex.Wasm.addr(c), Ex.Wasm.addr(n), rest, z, {{==}}, {SAFE('d','n')})")
for q in ["Nil{}","Con{_, Nil{}}","Con{_, Con{_, Nil{}}}"]: w(f"    case {q}:"); w(REFL)
w('')
SEG='Maybe.default(&2, List<&2, Word(8n)>, Ex.Wasm.at(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), e), Nil{})'
w(f"def exec.memory_init({S}, +e: U32, stack: Wr.Vs(), {Z}, {GB}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_init(x, e, stack, s)):\n  match stack:")
w(f"    case Con{{Sx.Wasm.Value.i32{{U32{{+n}}}}, Con{{Sx.Wasm.Value.i32{{U32{{+j}}}}, Con{{+d, +rest}}}}}}:\n      Wr.init.of(Ex.Wasm.Store.mem(s, x), live, ix, s, x, Ex.Wasm.addr(d), {SEG}, j, n, rest, z, {{==}}, {SAFE('d','Sx.Wasm.Value.i32{U32{n}}')})")
w("    case Nil{}:"); w(REFL); w("    case Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}:"); w(REFL); w("    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}}:"); w(REFL)
for v in V[1:]: w(f"    case Con{{Sx.Wasm.Value.i32{{U32{{_}}}}, Con{{{val(v)}, _}}}}:"); w(REFL)
for v in V[1:]: w(f"    case Con{{{val(v)}, _}}:"); w(REFL)
w('')
open('REPOS/bb-merge/pair-wasm/src/Targets/Wasm/Model/proofs/steps.bend','w',encoding='utf-8',newline='\n').write('\n'.join(o))
