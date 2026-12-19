import Base
import ../../../Wasm/impl.bend as W
import ./isolated.bend as Iso

def loop(body: Maybe<&2, List<&2, W.Wasm.Instr>>) -> Bool:
  match body:
    case None{}: True{}
    case Some{xs}: Iso.code(xs)

def labels(ls: List<&2, W.Wasm.Label>) -> Bool:
  match ls:
    case Nil{}: True{}
    case Con{W.Wasm.Label{_, body, rest, _}, outer}: loop(body) && (Iso.code(rest) && labels(outer))

def frame(f: W.Wasm.Frame) -> Bool:
  match f:
    case W.Wasm.Frame{xs, ls, _, _, _}: Iso.code(xs) && labels(ls)

def frames(fs: List<&2, W.Wasm.Frame>) -> Bool:
  match fs:
    case Nil{}: True{}
    case Con{f, rest}: frame(f) && frames(rest)

def ok(b: Bool) -> Data:
  {b == True{} : Bool}

def left(a: Bool, +b: Bool, +h: ok(a && b)) -> ok(a):
  match a:
    case True{}: {==}
    case False{}: h

def right(a: Bool, +b: Bool, +h: ok(a && b)) -> ok(b):
  match a:
    case True{}: h
    case False{}:
      %h : ok(_ && b)
      h

def both(a: Bool, +b: Bool, x: ok(a), y: ok(b)) -> ok(a && b):
  match a:
    case True{}: y
    case False{}: x

def safe(s: W.Wasm.Step) -> Data:
  match s:
    case W.Wasm.Step.next{f, _}: ok(frame(f))
    case W.Wasm.Step.call{f, g, _}: ok(frame(f) && frame(g))
    case W.Wasm.Step.done{_, _}: Unit
    case W.Wasm.Step.trap{_}: Unit

def found(f: Maybe<&2, W.Wasm.Func>) -> Bool:
  match f:
    case None{}: True{}
    case Some{g}: Iso.func(g)

def lookup.if(z: Bool, +f: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +i: U32, hf: ok(Iso.func(f)), hs: ok(found(W.Wasm.func.at(fs, i)))) ->
  ok(found(W.Wasm.func.at.if(z, f, u => W.Wasm.func.at(fs, i)))):
  match z:
    case True{}: hf
    case False{}: hs

def lookup(fs: List<&2, W.Wasm.Func>, +i: U32, +h: ok(Iso.funcs(fs))) -> ok(found(W.Wasm.func.at(fs, i))):
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}:
      lookup.if(U32.is_zero(i), f, rest, U32.sub(i, 1), left(Iso.func(f), Iso.funcs(rest), h),
        lookup(rest, U32.sub(i, 1), right(Iso.func(f), Iso.funcs(rest), h)))

def at(z: Bool, pred: Bool, +a: W.Wasm.Func, +o: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +j: U32) -> Maybe<&2, W.Wasm.Func>:
  W.Wasm.func.at.if(z, a, u => W.Wasm.func.at.if(pred, o, v => W.Wasm.func.at(fs, j)))

def impossible(b: Bool) -> Data:
  match b:
    case True{}: Empty
    case False{}: Unit

def contra(h: ok(False{})) -> Empty:
  %h : impossible(_)
  Unit{}

def same(z: Bool, pred: Bool, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +j: U32, h: ok(Iso.allowed(z, pred))) ->
  {at(z, pred, a, o, fs, j) == at(z, pred, a, p, fs, j) : Maybe<&2, W.Wasm.Func>}:
  match z:
    case True{}: {==}
    case False{}:
      match pred:
        case True{}: Empty.absurd({Some{o} == Some{p} : Maybe<&2, W.Wasm.Func>}, contra(h))
        case False{}: {==}

def hit(z: Bool, pred: Bool, +a: W.Wasm.Func, +o: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +j: U32, h: ok(Iso.allowed(z, pred)), ha: ok(Iso.func(a)), hs: ok(Iso.funcs(fs))) ->
  ok(found(at(z, pred, a, o, fs, j))):
  match z:
    case True{}: ha
    case False{}:
      match pred:
        case True{}: Empty.absurd(ok(Iso.func(o)), contra(h))
        case False{}: lookup(fs, j, hs)

def drop(ls: List<&2, W.Wasm.Label>, n: Nat, +h: ok(labels(ls))) ->
  ok(labels(List.drop(&2, W.Wasm.Label, ls, n))):
  match ls:
    case Nil{}: {==}
    case Con{W.Wasm.Label{+a, +body, +rest, +b}, +outer}:
      match n:
        case 0n: h
        case 1n+k:
          drop(outer, k, right(Iso.code(rest), labels(outer), right(loop(body), Iso.code(rest) && labels(outer), h)))

def branch(ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory, +h: ok(labels(ls))) ->
  safe(W.Wasm.step.br(ls, r, s, l, m)):
  match ls:
    case Nil{}: Unit{}
    case Con{W.Wasm.Label{+a, +body, +rest, +b}, +outer}:
      match body:
        case None{}: h
        case Some{+xs}: both(Iso.code(xs), Iso.code(xs) && (Iso.code(rest) && labels(outer)),
          left(Iso.code(xs), Iso.code(rest) && labels(outer), h), h)

def done(ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory, h: ok(labels(ls))) ->
  safe(W.Wasm.step.end(ls, r, s, l, m)):
  match ls:
    case Nil{}: Unit{}
    case Con{W.Wasm.Label{_, +body, +rest, _}, +outer}: right(loop(body), Iso.code(rest) && labels(outer), h)

def cond(b: Bool, +i: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.br_if.if(b, i, xs, ls, r, s, l, m)):
  match b:
    case True{}: h
    case False{}: branch(List.drop(&2, W.Wasm.Label, ls, U32.to_nat(i)), r, s, l, m,
      drop(ls, U32.to_nat(i), right(Iso.code(xs), labels(ls), h)))

def block(t: Maybe<&2, W.Wasm.Type>, b: Bool, +body: List<&2, W.Wasm.Instr>, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory,
  +hb: ok(Iso.code(body)), h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.block(t, Bool.pick(Maybe<&2, List<&2, W.Wasm.Instr>>, b, Some{body}, None{}), body, xs, ls, r, s, l, m)):
  match t:
    case None{}: Unit{}
    case Some{W.Wasm.Type{+p, +q}}:
      match b:
        case True{}: both(Iso.code(body), Iso.code(body) && (Iso.code(xs) && labels(ls)), hb,
          both(Iso.code(body), Iso.code(xs) && labels(ls), hb, h))
        case False{}: both(Iso.code(body), Iso.code(xs) && labels(ls), hb, h)

def invoke.of(t: Maybe<&2, W.Wasm.Type>, +n: Nat, +body: List<&2, W.Wasm.Instr>, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory,
  hb: ok(Iso.code(body)), h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.call.of(t, n, body, xs, ls, r, s, l, m)):
  match t:
    case None{}: Unit{}
    case Some{W.Wasm.Type{_, _}}: both(Iso.code(body) && True{}, Iso.code(xs) && labels(ls), both(Iso.code(body), True{}, hb, {==}), h)

def invoke(+ts: List<&2, W.Wasm.Type>, f: Maybe<&2, W.Wasm.Func>, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory,
  hb: ok(found(f)), h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.call(ts, f, xs, ls, r, s, l, m)):
  match f:
    case None{}: Unit{}
    case Some{W.Wasm.Func{+i, +n, +body}}: invoke.of(W.Wasm.type.at(ts, i), n, body, xs, ls, r, s, l, m, hb, h)

def peek(v: W.Wasm.Peek<U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.peeked(v, p, lim, gs, xs, ls, r, s, l)):
  match v:
    case W.Wasm.Peek{_, _}: h

def loaded(b: Bool, +w: Bool, +ea: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.loaded(b, w, ea, xs, ls, r, s, l, m)):
  match b:
    case False{}: Unit{}
    case True{}:
      match m:
        case W.Wasm.Memory{+p, +lim, +gs, +z}: peek(W.Wasm.load.of(w, z, ea), p, lim, gs, xs, ls, r, s, l, h)

def load(+o: U32, +w: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, s: List<&2, U32>, +l: List<&2, U32>, m: W.Wasm.Memory, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.load(o, w, xs, ls, r, s, l, m)):
  match s:
    case Nil{}: Unit{}
    case Con{+a, +ss}:
      match m:
        case W.Wasm.Memory{+p, +lim, +gs, +z}:
          loaded(W.Wasm.inside(p, a, o, w), U32.is_eq(w, 4), U32.add(a, o), xs, ls, r, ss, l, W.Wasm.Memory{p, lim, gs, z}, h)

def stored(b: Bool, +w: Bool, +ea: U32, +v: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, m: W.Wasm.Memory, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.stored(b, w, ea, v, xs, ls, r, s, l, m)):
  match b:
    case False{}: Unit{}
    case True{}:
      match m:
        case W.Wasm.Memory{_, _, _, _}: h

def store(+o: U32, +w: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, s: List<&2, U32>, +l: List<&2, U32>, m: W.Wasm.Memory, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.store(o, w, xs, ls, r, s, l, m)):
  match s:
    case Con{+v, Con{+a, +ss}}:
      match m:
        case W.Wasm.Memory{+p, +lim, +gs, +z}:
          stored(W.Wasm.inside(p, a, o, w), U32.is_eq(w, 4), U32.add(a, o), v, xs, ls, r, ss, l, W.Wasm.Memory{p, lim, gs, z}, h)
    case Con{_, Nil{}}: Unit{}
    case Nil{}: Unit{}

def grown(b: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +z: W.Wasm.Bytes, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.grown(b, p, n, lim, gs, z, xs, ls, r, s, l)):
  match b:
    case False{}: h
    case True{}: h

def within(b: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +z: W.Wasm.Bytes, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, h: ok(Iso.code(xs) && labels(ls))) ->
  safe(W.Wasm.step.within(b, p, n, lim, gs, z, xs, ls, r, s, l)):
  match b:
    case False{}: h
    case True{}: grown(W.Wasm.grants(gs), p, n, lim, List.drop(&2, Bool, gs, 1n), z, xs, ls, r, s, l, h)

def preserve(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, x: W.Wasm.Instr, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory,
  ha: ok(Iso.func(a)), hs: ok(Iso.funcs(fs)), +h: ok(Iso.code(Con{x, xs})), hl: ok(labels(ls))) ->
  safe(W.Wasm.step.instr(ts, Con{a, Con{o, fs}}, x, xs, ls, r, s, l, m)):
  match x:
    case W.Wasm.Instr.const{_}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.local_get{_}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.local_set{_}:
      match s:
        case Nil{}: Unit{}
        case Con{_, _}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.local_tee{_}:
      match s:
        case Nil{}: Unit{}
        case Con{_, _}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.op{_}:
      match s:
        case Nil{}: Unit{}
        case Con{_, Nil{}}: Unit{}
        case Con{_, Con{_, _}}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.eqz{}:
      match s:
        case Nil{}: Unit{}
        case Con{_, _}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.load{+o}: load(o, 4, xs, ls, r, s, l, m, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.load8_u{+o}: load(o, 1, xs, ls, r, s, l, m, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.store{+o}: store(o, 4, xs, ls, r, s, l, m, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.store8{+o}: store(o, 1, xs, ls, r, s, l, m, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.memory_size{}:
      match m:
        case W.Wasm.Memory{_, _, _, _}: both(Iso.code(xs), labels(ls), h, hl)
    case W.Wasm.Instr.memory_grow{}:
      match s:
        case Nil{}: Unit{}
        case Con{+d, +ss}:
          match m:
            case W.Wasm.Memory{+p, +lim, +gs, +z}:
              +n = U32.add(p, d)
              within(U32.is_ge(n, p) && U32.is_le(n, lim), p, n, lim, gs, z, xs, ls, r, ss, l, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.block{+bt, +body}: block(W.Wasm.blocktype(ts, bt), False{}, body, xs, ls, r, s, l, m,
      left(Iso.code(body), Iso.code(xs), h), both(Iso.code(xs), labels(ls), right(Iso.code(body), Iso.code(xs), h), hl))
    case W.Wasm.Instr.loop{+bt, +body}: block(W.Wasm.blocktype(ts, bt), True{}, body, xs, ls, r, s, l, m,
      left(Iso.code(body), Iso.code(xs), h), both(Iso.code(xs), labels(ls), right(Iso.code(body), Iso.code(xs), h), hl))
    case W.Wasm.Instr.br{+i}: branch(List.drop(&2, W.Wasm.Label, ls, U32.to_nat(i)), r, s, l, m,
      drop(ls, U32.to_nat(i), hl))
    case W.Wasm.Instr.br_if{+i}:
      match s:
        case Nil{}: Unit{}
        case Con{+c, +ss}: cond(U32.is_zero(c), i, xs, ls, r, ss, l, m, both(Iso.code(xs), labels(ls), h, hl))
    case W.Wasm.Instr.br_table{+indices, +d}:
      match s:
        case Nil{}: Unit{}
        case Con{+c, +ss}:
          +n = U32.to_nat(W.Wasm.br_table.target(indices, c, d))
          branch(List.drop(&2, W.Wasm.Label, ls, n), r, ss, l, m, drop(ls, n, hl))
    case W.Wasm.Instr.call{+i}:
      invoke(ts, W.Wasm.func.at(Con{a, Con{o, fs}}, i), xs, ls, r, s, l, m,
        hit(U32.is_zero(i), U32.is_zero(U32.sub(i, 1)), a, o, fs, U32.sub(U32.sub(i, 1), 1),
          left(Iso.target(i), Iso.code(xs), h), ha, hs),
        both(Iso.code(xs), labels(ls), right(Iso.target(i), Iso.code(xs), h), hl))

def equal(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, x: W.Wasm.Instr, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +s: List<&2, U32>, +l: List<&2, U32>, +m: W.Wasm.Memory, h: ok(Iso.code(Con{x, xs}))) ->
  {W.Wasm.step.instr(ts, Con{a, Con{o, fs}}, x, xs, ls, r, s, l, m) ==
   W.Wasm.step.instr(ts, Con{a, Con{p, fs}}, x, xs, ls, r, s, l, m) : W.Wasm.Step}:
  match x:
    case W.Wasm.Instr.const{_}: {==}
    case W.Wasm.Instr.local_get{_}: {==}
    case W.Wasm.Instr.local_set{_}: {==}
    case W.Wasm.Instr.local_tee{_}: {==}
    case W.Wasm.Instr.op{_}: {==}
    case W.Wasm.Instr.eqz{}: {==}
    case W.Wasm.Instr.load{+o}: {==}
    case W.Wasm.Instr.load8_u{+o}: {==}
    case W.Wasm.Instr.store{+o}: {==}
    case W.Wasm.Instr.store8{+o}: {==}
    case W.Wasm.Instr.memory_size{}: {==}
    case W.Wasm.Instr.memory_grow{}: {==}
    case W.Wasm.Instr.block{+bt, +body}: {==}
    case W.Wasm.Instr.loop{+bt, +body}: {==}
    case W.Wasm.Instr.br{+i}: {==}
    case W.Wasm.Instr.br_if{+i}: {==}
    case W.Wasm.Instr.br_table{+indices, +d}: {==}
    case W.Wasm.Instr.call{+i}:
      %same(U32.is_zero(i), U32.is_zero(U32.sub(i, 1)), a, o, p, fs, U32.sub(U32.sub(i, 1), 1), left(Iso.target(i), Iso.code(xs), h)) :
        {W.Wasm.step.call(ts, W.Wasm.func.at(Con{a, Con{o, fs}}, i), xs, ls, r, s, l, m) == W.Wasm.step.call(ts, _, xs, ls, r, s, l, m) : W.Wasm.Step}
      {==}

def step(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, f: W.Wasm.Frame, +m: W.Wasm.Memory,
  ha: ok(Iso.func(a)), hs: ok(Iso.funcs(fs)), +hf: ok(frame(f))) ->
  safe(W.Wasm.step(ts, Con{a, Con{o, fs}}, f, m)):
  match f:
    case W.Wasm.Frame{+body, +ls, +r, +s, +l}:
      match body:
        case Nil{}: done(ls, r, s, l, m, hf)
        case Con{+x, +xs}: preserve(ts, a, o, fs, x, xs, ls, r, s, l, m, ha, hs,
          left(Iso.code(Con{x, xs}), labels(ls), hf), right(Iso.code(Con{x, xs}), labels(ls), hf))

def agree(+ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, f: W.Wasm.Frame, +m: W.Wasm.Memory, hf: ok(frame(f))) ->
  {W.Wasm.step(ts, Con{a, Con{o, fs}}, f, m) == W.Wasm.step(ts, Con{a, Con{p, fs}}, f, m) : W.Wasm.Step}:
  match f:
    case W.Wasm.Frame{+body, +ls, +r, +s, +l}:
      match body:
        case Nil{}: {==}
        case Con{+x, +xs}: equal(ts, a, o, p, fs, x, xs, ls, r, s, l, m,
          left(Iso.code(Con{x, xs}), labels(ls), hf))

def stepped(+k: Nat, +ts: List<&2, W.Wasm.Type>, +old: List<&2, W.Wasm.Func>, +new: List<&2, W.Wasm.Func>, st: W.Wasm.Step, +cs: List<&2, W.Wasm.Frame>, +h: safe(st), hc: ok(frames(cs)),
  ih: @stack: List<&2, W.Wasm.Frame> -> @m: W.Wasm.Memory -> ok(frames(stack)) -> {W.Wasm.call.go(k, ts, old, stack, m) == W.Wasm.call.go(k, ts, new, stack, m) : W.Wasm.Call}) ->
  {W.Wasm.call.stepped(st, cs, stack => m => W.Wasm.call.go(k, ts, old, stack, m)) ==
   W.Wasm.call.stepped(st, cs, stack => m => W.Wasm.call.go(k, ts, new, stack, m)) : W.Wasm.Call}:
  match st:
    case W.Wasm.Step.trap{_}: {==}
    case W.Wasm.Step.done{+rs, +mem}:
      match cs:
        case Nil{}: {==}
        case Con{W.Wasm.Frame{+xs, +ls, +r, +s, +l}, +rest}:
          %ih(Con{W.Wasm.Frame{xs, ls, r, List.append(&2, U32, List.reverse(&2, U32, rs), s), l}, rest}, mem, hc) :
            {W.Wasm.call.plus(W.Wasm.call.go(k, ts, old, Con{W.Wasm.Frame{xs, ls, r, List.append(&2, U32, List.reverse(&2, U32, rs), s), l}, rest}, mem)) == W.Wasm.call.plus(_) : W.Wasm.Call}
          {==}
    case W.Wasm.Step.next{+f, +mem}:
      %ih(Con{f, cs}, mem, both(frame(f), frames(cs), h, hc)) :
        {W.Wasm.call.plus(W.Wasm.call.go(k, ts, old, Con{f, cs}, mem)) == W.Wasm.call.plus(_) : W.Wasm.Call}
      {==}
    case W.Wasm.Step.call{+f, +g, +mem}:
      %ih(Con{f, Con{g, cs}}, mem, both(frame(f), frame(g) && frames(cs), left(frame(f), frame(g), h),
        both(frame(g), frames(cs), right(frame(f), frame(g), h), hc))) :
        {W.Wasm.call.plus(W.Wasm.call.go(k, ts, old, Con{f, Con{g, cs}}, mem)) == W.Wasm.call.plus(_) : W.Wasm.Call}
      {==}

# Exact equality at the same fuel, including trap, memory and step count.
def go(fuel: Nat, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, stack: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory,
  +ha: ok(Iso.func(a)), +hs: ok(Iso.funcs(fs)), +hf: ok(frames(stack))) ->
  {W.Wasm.call.go(fuel, ts, Con{a, Con{o, fs}}, stack, mem) == W.Wasm.call.go(fuel, ts, Con{a, Con{p, fs}}, stack, mem) : W.Wasm.Call}:
  match fuel stack:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n++k Con{+f, +cs}:
      +h = left(frame(f), frames(cs), hf)
      +old: List<&2, W.Wasm.Func> = Con{a, Con{o, fs}}
      +new: List<&2, W.Wasm.Func> = Con{a, Con{p, fs}}
      %agree(ts, a, o, p, fs, f, mem, h) :
        {W.Wasm.call.go(1n+k, ts, old, Con{f, cs}, mem) == W.Wasm.call.stepped(_, cs, ys => m => W.Wasm.call.go(k, ts, new, ys, m)) : W.Wasm.Call}
      stepped(k, ts, old, new, W.Wasm.step(ts, old, f, mem), cs, step(ts, a, o, fs, f, mem, ha, hs, h),
        right(frame(f), frames(cs), hf), ys => m => hy => go(k, ts, a, o, p, fs, ys, m, ha, hs, hy))

def call(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +q: Nat, f: W.Wasm.Func, +args: List<&2, U32>, +mem: W.Wasm.Memory,
  ha: ok(Iso.func(a)), hs: ok(Iso.funcs(fs)), hf: ok(Iso.func(f))) ->
  {W.Wasm.call(fuel, ts, Con{a, Con{o, fs}}, q, f, args, mem) == W.Wasm.call(fuel, ts, Con{a, Con{p, fs}}, q, f, args, mem) : W.Wasm.Call}:
  match f:
    case W.Wasm.Func{_, +n, +xs}:
      go(fuel, ts, a, o, p, fs, [W.Wasm.Frame{xs, [], q, [], List.append(&2, U32, args, List.replicate(U32, n, 0))}], mem,
        ha, hs, both(Iso.code(xs) && True{}, True{}, both(Iso.code(xs), True{}, hf, {==}), {==}))

# The assembly guard checks the original table once. The new run may
# contain arbitrary instructions because no surviving path calls it.
def alloc(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +o: W.Wasm.Func, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>, +q: Nat, +args: List<&2, U32>, +mem: W.Wasm.Memory,
  +h: ok(Iso.funcs(Con{a, Con{o, fs}}))) ->
  {W.Wasm.call(fuel, ts, Con{a, Con{o, fs}}, q, a, args, mem) == W.Wasm.call(fuel, ts, Con{a, Con{p, fs}}, q, a, args, mem) : W.Wasm.Call}:
  +ha = left(Iso.func(a), Iso.funcs(Con{o, fs}), h)
  call(fuel, ts, a, o, p, fs, q, a, args, mem, ha,
    right(Iso.func(o), Iso.funcs(fs), right(Iso.func(a), Iso.funcs(Con{o, fs}), h)), ha)

def resume(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +a: W.Wasm.Func, +ty: U32, +n: Nat, +xs: List<&2, W.Wasm.Instr>, +p: W.Wasm.Func, +fs: List<&2, W.Wasm.Func>,
  +q: Nat, +locals: List<&2, U32>, +mem: W.Wasm.Memory, +h: ok(Iso.funcs(Con{a, Con{W.Wasm.Func{ty, n, xs}, fs}}))) ->
  {W.Wasm.call.go(fuel, ts, Con{a, Con{W.Wasm.Func{ty, n, xs}, fs}}, [W.Wasm.Frame{xs, [], q, [], locals}], mem) ==
   W.Wasm.call.go(fuel, ts, Con{a, Con{p, fs}}, [W.Wasm.Frame{xs, [], q, [], locals}], mem) : W.Wasm.Call}:
  +hr = right(Iso.func(a), Iso.code(xs) && Iso.funcs(fs), h)
  go(fuel, ts, a, W.Wasm.Func{ty, n, xs}, p, fs, [W.Wasm.Frame{xs, [], q, [], locals}], mem,
    left(Iso.func(a), Iso.code(xs) && Iso.funcs(fs), h), right(Iso.code(xs), Iso.funcs(fs), hr),
    both(Iso.code(xs) && True{}, True{}, both(Iso.code(xs), True{}, left(Iso.code(xs), Iso.funcs(fs), hr), {==}), {==}))

