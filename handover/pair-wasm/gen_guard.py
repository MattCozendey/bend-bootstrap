import re
P='REPOS/bb-merge/pair-wasm/src/Targets/Wasm/Model/'
s=open(P+'proofs/guard.bend',encoding='utf-8').read()
s=s[:s.index('# a call has steps, unless it ends in another way')]
walk=lambda f,n,fs,st,c:f'W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, {f}, {n}, fx, {fs}, {st}, {c})'
FR='Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}'
s+=f'''# a call that gives values has 1 step or more
def Counts(c: W.Wasm.Call) -> Data:
  match c:
    case W.Wasm.Call.done{{_, _, _, 0n}}:
      Empty
    case _:
      Unit

def CountsAll(-u: Ca.Continue()) -> Type:
  @+fs: Ca.Fs() -> @+s: Ex.Wasm.Store -> @+cs: Ca.Cs() -> Counts(u(fs, s, cs))

def pushed.counts(ok: Bool, +fs: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), -u: Ca.Continue(), k: CountsAll(u)) -> Counts(W.Wasm.call.pushed(ok, fs, s, cs, u)):
  match ok:
    case True{{}}:
      k(fs)(s)(cs)
    case False{{}}:
      Unit{{}}

def stepped.counts(t: Ex.Wasm.Step, callers: Ca.Fs(), +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), k: CountsAll(u)) -> Counts(W.Wasm.call.stepped(t, callers, cs, 1n+n, u)):
  match t callers:
    case Ex.Wasm.Step.next{{+f, +s}} +fs:
      k(Con{{f, fs}})(s)(cs)
    case Ex.Wasm.Step.call{{+callee, +caller, +s}} +fs:
      pushed.counts(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), Con{{callee, Con{{caller, fs}}}}, s, List.drop(&2, Nat, cs, 1n), u, k)
    case Ex.Wasm.Step.tail{{+callee, +s}} +fs:
      k(Con{{callee, fs}})(s)(cs)
    case Ex.Wasm.Step.done{{_, _}} Nil{{}}:
      Unit{{}}
    case Ex.Wasm.Step.done{{+rs, +s}} Con{{{FR}, +rest}}:
      k(Con{{Ex.Wasm.Frame{{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}}, rest}})(s)(cs)
    case Ex.Wasm.Step.trap{{_}} _:
      Unit{{}}
    case Ex.Wasm.Step.throw{{_, _}} Nil{{}}:
      Unit{{}}
    case Ex.Wasm.Step.throw{{+a, +s}} Con{{{FR}, +rest}}:
      k(Con{{Ex.Wasm.Frame{{Con{{Sx.Wasm.Instr.throw_ref{{}}, code}}, labels, results, Con{{Sx.Wasm.Value.exn{{a}}, stack}}, locals}}, rest}})(s)(cs)

def guarded.counts(ok: Bool, +t: Ex.Wasm.Step, +callers: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), k: CountsAll(u), e: {{ok == True{{}} : Bool}}) ->
  Counts(Wh.Wasm.guarded(ok, s, t, x => W.Wasm.call.stepped(x, callers, cs, 1n+n, u))):
  match ok:
    case True{{}}:
      stepped.counts(t, callers, cs, n, u, k)
    case False{{}}:
      K.ff(Empty, e)

def walk.counts(fuel: Nat, frames: Ca.Fs(), +win: Wh.Wasm.Window, -free: Free(win), +n: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs()) -> Counts({walk('fuel','n','frames','s','cs')}):
  match fuel frames:
    case 0n _:
      Unit{{}}
    case 1n+_ Nil{{}}:
      Unit{{}}
    case 1n++k Con{{+f, +callers}}:
      guarded.counts(Wh.Wasm.access(win, f), Ex.Wasm.step(fx, f, s), callers, s, cs, n, fs => s2 => c => {walk('k','1n+n','fs','s2','c')}, +fs => +s2 => +c => walk.counts(k, fs, win, free, 1n+n, fx, s2, c), free(f))
'''
WIN='Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}'
s+=f'''
def with.counts(func: Sx.Wasm.Func, +win: Wh.Wasm.Window, -free: Free(win), +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) -> Counts(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, fx, q, func, args, s, cs)):
  match func:
    case Sx.Wasm.Func{{_, +ls, +body}}:
      pushed.counts(W.Wasm.grants.call(cs, 1n), [Ex.Wasm.Frame{{body, Nil{{}}, q, Nil{{}}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}}], s, List.drop(&2, Nat, cs, 1n),
        fs => s2 => c => {walk('fuel','0n','fs','s2','c')}, +fs => +s2 => +c => walk.counts(fuel, fs, win, free, 0n, fx, s2, c))

def ran.free(c: W.Wasm.Call, +d: W.Wasm.Call, +fx: Ex.Wasm.Fixed, h: Agrees(c, d), n: Counts(c)) -> {{Wh.Wasm.ran(W.Wasm.invoked(c, fx)) == Some{{W.Wasm.invoked(d, fx)}} : MI()}}:
  match c:
    case W.Wasm.Call.done{{+vs, +s, +cs, 0n}}:
      Empty.absurd({{Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.done{{vs, s, cs, 0n}}, fx)) == Some{{W.Wasm.invoked(d, fx)}} : MI()}}, n)
'''
for pat,t in [('done{+vs, +s, +cs, 1n++m}','done{vs, s, cs, 1n+m}'),('trap{+s, +cs}','trap{s, cs}'),('exception{+s, +cs}','exception{s, cs}'),('out_of_stack{+s, +cs}','out_of_stack{s, cs}'),('not_done{}','not_done{}')]:
    s+=f'''    case W.Wasm.Call.{pat}:
      %h : {{Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.{t}, fx)) == Some{{W.Wasm.invoked(_, fx)}} : MI()}}
      {{==}}
'''
s+=f'''
# LEMMA
def function.free(+func: Sx.Wasm.Func, +win: Wh.Wasm.Window, -free: Free(win), +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {{Wh.Wasm.function(win, Some{{func}}, fuel, fx, args, s, cs) == Some{{W.Wasm.invoked(W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx)}} : MI()}}:
  ran.free(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, fx, 1n, func, args, s, cs), W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx, with.agrees(func, win, fuel, fx, 1n, args, s, cs), with.counts(func, win, free, fuel, fx, 1n, args, s, cs))

# No range, no view and no mapped input
# -------------------------------------

def outside(+a: Nat, n: Nat, +k: Nat) -> {{(H.Live.safe(H.Live{{k, Tr.Tree.none{{}}, Tr.Tree.none{{}}}}, a, n) && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), 0n) || Nat.is_le(0n, a))) == True{{}} : Bool}}:
  match n:
    case 0n:
      {{==}}
    case 1n++m:
      %Equal.sym(Bool, Nat.is_le(0n, a), True{{}}, K.le.of_zero(a)) : {{Bool.or(Nat.is_le(Nat.add(a, 1n+m), 0n), _) == True{{}} : Bool}}
      K.or.t(Nat.is_le(Nat.add(a, 1n+m), 0n))

def allows.free(+ix: U32, +w: Bool, +k: Nat, +x: U32, +a: Nat, +n: Nat) -> {{Wh.Wasm.allows({WIN}, x, a, n) == True{{}} : Bool}}:
  %Equal.sym(Bool, H.Live.safe(H.Live{{k, Tr.Tree.none{{}}, Tr.Tree.none{{}}}}, a, n) && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), 0n) || Nat.is_le(0n, a)), True{{}}, outside(a, n, k)) : {{Bool.or(Bool.not(U32.is_eq(ix, x)), _) == True{{}} : Bool}}
  K.or.t(Bool.not(U32.is_eq(ix, x)))

def store.free(+ix: U32, +w: Bool, +k: Nat, ma: Sx.Wasm.Memarg, +bits: Maybe<&2, Nat>, stack: List<&2, Sx.Wasm.Value>) -> {{Wh.Wasm.store({WIN}, ma, bits, stack) == True{{}} : Bool}}:
  match ma stack:
    case Sx.Wasm.Memarg{{+x, _, +c}} Con{{+v, Con{{+a, _}}}}:
      allows.free(ix, w, k, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset({WIN}, a, Ex.Wasm.store.kind(bits, v), c)), Wh.Wasm.width(bits, v))
    case Sx.Wasm.Memarg{{_, _, _}} Nil{{}}:
      {{==}}
    case Sx.Wasm.Memarg{{_, _, _}} Con{{_, Nil{{}}}}:
      {{==}}

def bulk.free(+ix: U32, +w: Bool, +k: Nat, +x: U32, stack: List<&2, Sx.Wasm.Value>) -> {{Wh.Wasm.bulk({WIN}, x, stack) == True{{}} : Bool}}:
  match stack:
    case Con{{+n, Con{{_, Con{{+d, _}}}}}}:
      allows.free(ix, w, k, x, Word.to_nat(64n, Ex.Wasm.addr(d)), Word.to_nat(64n, Ex.Wasm.addr(n)))
    case Nil{{}}:
      {{==}}
    case Con{{_, Nil{{}}}}:
      {{==}}
    case Con{{_, Con{{_, Nil{{}}}}}}:
      {{==}}

# LEMMA
def free(+ix: U32, +w: Bool, +k: Nat, f: Ex.Wasm.Frame) -> {{Wh.Wasm.access({WIN}, f) == True{{}} : Bool}}:
  match f:
    case Ex.Wasm.Frame{{Nil{{}}, _, _, _, _}}:
      {{==}}
'''
step=open(P+'proofs/step.bend',encoding='utf-8').read()
hit={'store':('store{_, +bits, +ma}','store.free(ix, w, k, ma, bits, stack)'),'vstore':('vstore{+ma}','store.free(ix, w, k, ma, None{}, stack)'),'vstore_lane':('vstore_lane{+j, +ma, _}','store.free(ix, w, k, ma, Some{j}, stack)'),
'memory_fill':('memory_fill{+x}','bulk.free(ix, w, k, x, stack)'),'memory_copy':('memory_copy{+x, _}','bulk.free(ix, w, k, x, stack)'),'memory_init':('memory_init{+x, _}','bulk.free(ix, w, k, x, stack)')}
for m in re.finditer(r'case Sx\.Wasm\.Instr\.(\w+)\{([^}]*)\}:',step):
    n,a=m.groups(); a=', '.join('_' for q in a.split(',') if q.strip())
    pat,pf=hit.get(n,(n+'{'+a+'}','{==}'))
    s+=f"    case Ex.Wasm.Frame{{Con{{Sx.Wasm.Instr.{pat}, _}}, _, _, {'+stack' if n in hit else '_'}, _}}:\n      {pf}\n"
open(P+'proofs/guard.bend','w',encoding='utf-8',newline='\n').write(s)
