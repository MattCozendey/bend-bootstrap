import sys
p=sys.argv[1]; s=open(p,encoding='utf-8').read().rstrip('\n')+'\n'
mark='\n# The zeros over a mapped input\n'
if mark in s: s=s[:s.index(mark)]
V=['i32','i64','f32','f64','v128','null','func','exn','extern']
T=['halt{_}','out_of_memory{}','out_of_stack{}','no_result{}','unsupported{}','trap{}','not_done{}']
I2='W.Wasm.Instance{fx2, s2, cs}'
P='+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store'
HS='+hs: {H.Live.safe(live, U32.to_nat(a), Ip.Len(xs)) == True{} : Bool}'
o=[mark+'# -----------------------------\n'];w=o.append
w(f'''def zero.done(r: So.MM(), {P}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +m0: Mm.Wasm.Mem, +e: {{fx == fx2 : Ex.Wasm.Fixed}}, +hx: {{W.Wasm.host.index(fx2) == Some{{ix}} : MU()}}, +z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)), t: So.To(live, ix, s, s2),
  +h: {{Ex.Wasm.Store.mem(s2, ix) == Some{{m0}} : So.MM()}}, k: Kp.Made(live, m0, r)) -> Reply.to(live, ix, fx, s, Some{{Wh.Wasm.unmapped(q, {I2}, r)}}):
  match r:
    case None{{}}:
      Unit{{}}
    case Some{{+y}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx2), Some{{ix}}, hx) : ({{fx == fx2 : Ex.Wasm.Fixed}} & So.To(live, ix, s, Ex.Wasm.Store.with_mem(s2, Maybe.default(&2, U32, _, 0), y)))
      (e, Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s2, ix, y), ix), t, So.with(live, ix, s2, ix, m0, y, z, h, _ => k)))

def zero.mem(m: So.MM(), {P}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), +e: {{fx == fx2 : Ex.Wasm.Fixed}}, +hx: {{W.Wasm.host.index(fx2) == Some{{ix}} : MU()}}, +z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)), t: So.To(live, ix, s, s2),
  +h: {{Ex.Wasm.Store.mem(s2, ix) == m : So.MM()}}, {HS}) ->
  Reply.to(live, ix, fx, s, Some{{Wh.Wasm.unmapped(q, {I2}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}}):
  match m:
    case None{{}}:
      Unit{{}}
    case Some{{+m0}}:
      zero.done(Mm.Wasm.Mem.write(m0, Ex.Wasm.w64(a), H.InputImage.clear(xs)), live, ix, fx, s, fx2, s2, cs, q, m0, e, hx, z, t, h, Ip.cleared(live, m0, a, xs, (%h : Kp.Sized(_); z), hs))

def zero.both({P}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), +e: {{fx == fx2 : Ex.Wasm.Fixed}}, +hx: {{W.Wasm.host.index(fx2) == Some{{ix}} : MU()}}, {HS},
  k: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)) & So.To(live, ix, s, s2)) -> Reply.to(live, ix, fx, s, Some{{Wh.Wasm.unmapped(q, {I2}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, W.Wasm.run.mem({I2}), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}}):
  (+z, t) = k
  %Equal.sym(MU(), W.Wasm.host.index(fx2), Some{{ix}}, hx) : Reply.to(live, ix, fx, s, Some{{Wh.Wasm.unmapped(q, {I2}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Maybe.bind(&2, U32, Mm.Wasm.Mem, _, k => Ex.Wasm.Store.mem(s2, k)), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}})
  zero.mem(Ex.Wasm.Store.mem(s2, ix), live, ix, fx, s, fx2, s2, cs, q, a, xs, e, hx, z, t, {{==}}, hs)

def zero({P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), {HS}, h: {{fx == fx2 : Ex.Wasm.Fixed}} & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Some{{Wh.Wasm.unmapped(q, {I2}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, W.Wasm.run.mem({I2}), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}}):
  (+e, t) = h
  zero.both(live, ix, fx, s, fx2, s2, cs, q, a, xs, e, (%e : {{W.Wasm.host.index(_) == Some{{ix}} : MU()}}; hx), hs, keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), t))

def finish(mapped: Bool, t: Maybe<&2, W.Wasm.Turn>, {P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +a: U32, +xs: Ip.Bs(), {HS}, h: Turn.to(live, ix, fx, s, t)) -> Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, t, a, xs)):
  match mapped t:
    case True{{}} None{{}}:
      Unit{{}}
    case False{{}} None{{}}:
      Unit{{}}
    case True{{}} Some{{W.Wasm.Turn.effect{{+q, W.Wasm.Instance{{+fx2, +s2, +cs}}, _}}}}:
      zero(live, ix, fx, s, hx, fx2, s2, cs, q, a, xs, hs, h)
    case False{{}} Some{{W.Wasm.Turn.effect{{_, W.Wasm.Instance{{_, _, _}}, _}}}}:
      h''')
for b in ['True','False']:
    for t in T: w(f'    case {b}{{}} Some{{W.Wasm.Turn.{t}}}:\n      Unit{{}}')
IN='W.Wasm.Instance{fx, s, cs}'
XR='W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run())'
HN='+hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}'
WW=lambda q,m:f'Bool.pick(Maybe<&2, W.Wasm.Turn>, {q}, Wh.Wasm.written(live, Wh.Wasm.project(W.Wasm.run.mem({IN}), a, n, xs), {XR}, fuel, {IN}, a, n, {m}), None{{}})'
w(f'''
# The whole slice
# ---------------

# ok: whether the bytes of the input are safe to write. If not, the slice gives None
def after(full: Bool, ok: Bool, mapped: Bool, {P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), {HN}, +hs: {{H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == ok : Bool}}) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, full, {IN}, fuel, a, n, xs), a, xs)):
  match full ok mapped:
    case True{{}} _ True{{}}:
      Unit{{}}
    case True{{}} _ False{{}}:
      Unit{{}}
    case False{{}} True{{}} +mp:
      finish(mp, Wh.Wasm.watch(live, mp, False{{}}, {IN}, fuel, a, n, xs), live, ix, fx, s, hx, a, xs, (%Equal.sym(Nat, Ip.Len(xs), U32.to_nat(n), hn) : {{H.Live.safe(live, U32.to_nat(a), _) == True{{}} : Bool}}; hs), watch(False{{}}, live, ix, fx, hx, s, cs, fuel, a, n, mp, xs, z, hn))
    case False{{}} False{{}} True{{}}:
      %Equal.sym(Bool, H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), False{{}}, hs) : Reply.to(live, ix, fx, s, Wh.Wasm.finish(True{{}}, {WW('_','True{}')}, a, xs))
      Unit{{}}
    case False{{}} False{{}} False{{}}:
      %Equal.sym(Bool, H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), False{{}}, hs) : Reply.to(live, ix, fx, s, Wh.Wasm.finish(False{{}}, {WW('_','False{}')}, a, xs))
      Unit{{}}

def reply.trans(r: Maybe<&2, H.Pulse<Wh.Wasm.Resident>>, {P}, +fx1: Ex.Wasm.Fixed, +s1: Ex.Wasm.Store, +e: {{fx == fx1 : Ex.Wasm.Fixed}}, t: So.To(live, ix, s, s1), g: Reply.to(live, ix, fx1, s1, r)) -> Reply.to(live, ix, fx, s, r):
  match r:
    case None{{}}:
      Unit{{}}
    case Some{{H.Pulse.end{{_, _}}}}:
      Unit{{}}
    case Some{{H.Pulse.reply{{Wh.Wasm.Resident.new{{_, _}}, _}}}}:
      g
    case Some{{H.Pulse.reply{{Wh.Wasm.Resident.closed{{_}}, _}}}}:
      g
    case Some{{H.Pulse.reply{{Wh.Wasm.Resident.live{{W.Wasm.Instance{{+fx2, +s2, _}}}}, _}}}}:
      (e2, h) = g
      (Equal.trans(Ex.Wasm.Fixed, fx, fx1, fx2, e, e2), Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s1, ix), Ex.Wasm.Store.mem(s2, ix), t, h))

def alloced.both({P}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), +e: {{fx == fx2 : Ex.Wasm.Fixed}}, +hx: {{W.Wasm.host.index(fx2) == Some{{ix}} : MU()}}, {HN}, k: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)) & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), {I2}, fuel, a, n, xs), a, xs)):
  (+z, t) = k
  reply.trans(Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), {I2}, fuel, a, n, xs), a, xs), live, ix, fx, s, fx2, s2, e, t,
    after(U32.is_eq(a, 4294967295), H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), mapped, live, ix, fx2, s2, hx, cs, fuel, a, n, xs, z, hn, {{==}}))

def alloced({P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), {HN}, h: {{fx == fx2 : Ex.Wasm.Fixed}} & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), {I2}, fuel, a, n, xs), a, xs)):
  (+e, t) = h
  alloced.both(live, ix, fx, s, fx2, s2, cs, mapped, fuel, a, n, xs, e, (%e : {{W.Wasm.host.index(_) == Some{{ix}} : MU()}}; hx), hn, keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), t))

def mapped.to(r: Maybe<&2, W.Wasm.Invoked>, {P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +mapped: Bool, +fuel: Nat, +n: U32, +xs: Ip.Bs(), {HN}, h: Ca.Ran.to(live, ix, fx, s, r)) -> Reply.to(live, ix, fx, s, Wh.Wasm.mapped(live, mapped, r, fuel, n, xs)):
  match r:
    case None{{}}:
      Unit{{}}
    case Some{{W.Wasm.Invoked.values{{Con{{Sx.Wasm.Value.i32{{+a}}, _}}, W.Wasm.Instance{{+fx2, +s2, +cs}}, +used}}}}:
      alloced(live, ix, fx, s, hx, fx2, s2, cs, mapped, Nat.sub(fuel, used), a, n, xs, hn, h)
    case Some{{W.Wasm.Invoked.values{{Nil{{}}, W.Wasm.Instance{{_, _, _}}, _}}}}:
      Unit{{}}''')
for v in V[1:]: w(f'    case Some{{W.Wasm.Invoked.values{{Con{{Sx.Wasm.Value.{v}{{_}}, _}}, W.Wasm.Instance{{_, _, _}}, _}}}}:\n      Unit{{}}')
for c in ['trap{_}','exception{_}','out_of_stack{_}','not_done{}','unsupported{}']: w(f'    case Some{{W.Wasm.Invoked.{c}}}:\n      Unit{{}}')
XA='W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc())'
w(f'''
def borrow(len: MU(), {P}, +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +e: {{W.Wasm.length32(xs) == len : MU()}}) -> Reply.to(live, ix, fx, s, Wh.Wasm.borrow(live, mapped, len, fuel, {IN}, xs)):
  match len:
    case None{{}}:
      Unit{{}}
    case Some{{+n}}:
      mapped.to(Wh.Wasm.alloc(live, {XA}, fuel, {IN}, n), live, ix, fx, s, hx, mapped, fuel, n, xs, Ip.length(xs, n, e), alloc({XA}, live, ix, fx, hx, s, cs, fuel, n, z))

# LEMMA
def drive.live({P}, +cs: Ca.Cs(), +hx: {{W.Wasm.host.index(fx) == Some{{ix}} : MU()}}, +mapped: Bool, +fuel: Nat, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> Reply.to(live, ix, fx, s, Wh.Wasm.input(live, mapped, fuel, {IN}, xs)):
  borrow(W.Wasm.length32(xs), live, ix, fx, s, hx, cs, mapped, fuel, xs, z, {{==}})
''')
open(p,'w',encoding='utf-8',newline='\n').write(s+'\n'.join(o))
