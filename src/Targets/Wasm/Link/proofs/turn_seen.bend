# Link: what the host gets of a call
# ==================================
#
# Seen: what the host gets of a call with the fuel g, when Native says r of it with the
# fuel k. b is more than the steps that the call takes. alloc, run: the calls of the host.

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../Model/impl.bend as Wm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/model.bend as Ml
import ../../shared/proofs/blind_ok.bend as Bo
import ../../shared/proofs/canon.bend as Cn
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./world.bend as Wl
import ./does.bend as Do
import ./called.bend as Cl
import ./ins_call.bend as Ic
import ./host.bend as Ho
import ./turn_call.bend as Tc
import ../../../../Shared/proofs/nums.bend as Nms

# What the host gets
# ------------------

# the call does not end with the fuel g
def Early(+g: Nat, +b: Nat, -v: Wm.Wasm.Invoked) -> Data:
  K.P2({v == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}, {Nat.is_lt(g, b) == True{} : Bool})

# the engine, with the answers cs, refuses a call that a program may need
def Refused(+cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  K.P2({Do.Holds(cs) == False{} : Bool}, Sigma<&2, &2, Wm.Wasm.Instance, i => {v == Wm.Wasm.Invoked.out_of_stack{i} : Wm.Wasm.Invoked}>)

# the instance after a call has the tables of the one before
def Same(-o: Ms.Out, -q: Ms.Out) -> Data:
  {Ms.Out.tables(q) == Ms.Out.tables(o) : List<&2, Ex.Wasm.Tab>}

# the low half of the word w, and the instance in the state s
def Value(+w: Nt.Wd, +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), ds => Sigma<&2, &2, Nat, used => Sigma<&2, &2, Ms.Out, q =>
    K.P2({v == Wm.Wasm.Invoked.values{[S.I(lo)], Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds}, used} : Wm.Wasm.Invoked},
      K.P2(Re.Is(n, w, hi, lo), K.P2(Do.Glob(fx, n, gl, mem, s), K.P2(Do.Keeps(cs, ds), K.P2(Same(o, q), K.P2({Nat.is_le(used, g) == True{} : Bool}, {Nat.is_le(used, b) == True{} : Bool}))))))>>>>>>>

def Seen(r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      Either<&2, &2, Early(g, b, v), Either<&2, &2, Refused(cs, v), Value(w, s, g, b, fx, o, n, cs, v)>>
    case Nt.Res.trap{}:
      Either<&2, &2, Early(g, b, v), Either<&2, &2, Refused(cs, v), Sigma<&2, &2, Wm.Wasm.Instance, i => {v == Wm.Wasm.Invoked.trap{i} : Wm.Wasm.Invoked}>>>
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, v), {v == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>

def seen.refused(r: Nt.Res, -k: Nat, -g: Nat, -b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -v: Wm.Wasm.Invoked, h: Refused(cs, v)) -> Seen(r, k, g, b, fx, o, n, cs, v):
  match r:
    case Nt.Res.ret{_, _}:
      Inr{Inl{h}}
    case Nt.Res.trap{}:
      Inr{Inl{h}}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Inr{Inl{h}}

# Fuel
# ----

def le.not(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n +b0:
      K.ft({Nat.is_lt(b0, 0n) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_le(0n, b0), False{}, Equal.sym(Bool, Nat.is_le(0n, b0), True{}, K.le.of_zero(b0)), h))
    case 1n+_ 0n:
      {==}
    case 1n+x 1n+y:
      le.not(x, y, h)

# a run that ends within a steps, with the fuel g
def Ended(-e: R.End, -s: Ex.Wasm.Store, -ds: Do.Asks(), +g: Nat, +a: Nat, -v: Wm.Wasm.Call) -> Data:
  Either<&2, &2, K.P2({v == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, {Nat.is_lt(g, a) == True{} : Bool}),
    Sigma<&2, &2, Cn.Bits(), b => Sigma<&2, &2, Nat, u => K.P2({v == Ml.End.call(e, Bo.With(s, b), ds, u) : Wm.Wasm.Call}, K.P2({Nat.is_le(u, g) == True{} : Bool}, {Nat.is_le(u, a) == True{} : Bool}))>>>

def ended.at(+j: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +ds: Do.Asks(), +a: Nat, +eb: {Nat.is_le(1n+j, g) == True{} : Bool}, +hl: Ml.Long(j, fx, c), +ha: {Nat.is_le(1n+j, a) == True{} : Bool}, h: Bo.Off(Ml.Real.steps(1n+j, fx, c), e, s, ds)) ->
  Ended(e, s, ds, g, a, Ml.resume(g, 0n, fx, c)):
  (+b, h1) = h
  Inr{(b, (1n+j, ((%K.le.sub(1n+j, g, eb) : {Ml.resume(_, 0n, fx, c) == Ml.End.call(e, Bo.With(s, b), ds, 1n+j) : Wm.Wasm.Call};
    %K.add.zero(j) : {Ml.resume(Nat.add(1n+j, Nat.sub(g, 1n+j)), 0n, fx, c) == Ml.End.call(e, Bo.With(s, b), ds, 1n+_) : Wm.Wasm.Call};
    Ml.done(j, fx, c, e, Bo.With(s, b), ds, hl, h1, Nat.sub(g, 1n+j), 0n)
    : {Ml.resume(g, 0n, fx, c) == Ml.End.call(e, Bo.With(s, b), ds, 1n+j) : Wm.Wasm.Call}), (eb, ha))))}

def ended.if(b: Bool, +j: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +ds: Do.Asks(), +a: Nat, +eb: {Nat.is_le(1n+j, g) == b : Bool}, +ho: {Bo.End.ours(e) == True{} : Bool}, +hl: R.Long(j, fx, c), +ha: {Nat.is_le(1n+j, a) == True{} : Bool}, +h: {R.Cfg.steps(1n+j, fx, c) == R.Cfg.off{e, s, ds} : R.Cfg}) ->
  Ended(e, s, ds, g, a, Ml.resume(g, 0n, fx, c)):
  match b:
    case True{}:
      ended.at(j, g, fx, c, e, s, ds, a, eb, Bo.long(j, fx, c, hl), ha, Bo.ends(1n+j, fx, c, e, s, ds, ho, h))
    case False{}:
      +l = {le.not(1n+j, g, eb) : {Nat.is_lt(g, 1n+j) == True{} : Bool}}
      +lj = {K.lt.le(g, 1n+j, l) : {Nat.is_le(g, j) == True{} : Bool}}
      Inl{(Ml.not_done(g, fx, c, Ml.shorter(g, Nat.sub(j, g), fx, c, (%Equal.sym(Nat, Nat.add(g, Nat.sub(j, g)), j, K.le.sub(g, j, lj)) : Ml.Long(_, fx, c); Bo.long(j, fx, c, hl) : Ml.Long(Nat.add(g, Nat.sub(j, g)), fx, c))), 0n), K.lt.le.lt(g, 1n+j, a, l, ha))}

def ended.of(+g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +ds: Do.Asks(), +a: Nat, ho: {Bo.End.ours(e) == True{} : Bool}, x: R.Ends(fx, c, e, s, ds, a)) -> Ended(e, s, ds, g, a, Ml.resume(g, 0n, fx, c)):
  (+j, q) = x
  (q1, h) = q
  (hl, ha) = q1
  ended.if(Nat.is_le(1n+j, g), j, g, fx, c, e, s, ds, a, {==}, ho, hl, ha, h)

# the run ends in our code (ho)
def ended(+g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +ds: Do.Asks(), +a: Nat, ho: {Bo.End.ours(e) == True{} : Bool}, +hc: {R.Cfg.is_on(c) == True{} : Bool}, p: R.Goes(fx, c, R.Cfg.off{e, s, ds}, a, 0n)) -> Ended(e, s, ds, g, a, Ml.resume(g, 0n, fx, c)):
  ended.of(g, fx, c, e, s, ds, a, ho, R.ends(fx, c, e, s, ds, a, 0n, hc, p))

# What the run gives
# ------------------

# the host's view of a run from c with the fuel g
def Got(g: Nat, +fx: Ex.Wasm.Fixed, c: R.Cfg) -> Wm.Wasm.Invoked:
  Wm.Wasm.invoked(Ml.resume(g, 0n, fx, c), fx)

def got.early(-fx: Ex.Wasm.Fixed, +g: Nat, +b: Nat, -v: Wm.Wasm.Call, h: K.P2({v == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, {Nat.is_lt(g, b) == True{} : Bool})) -> Early(g, b, Wm.Wasm.invoked(v, fx)):
  (e, l) = h
  (Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, x => Wm.Wasm.invoked(x, fx), v, Wm.Wasm.Call.not_done{}, e), l)

def refuse.of(+g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +ds: Do.Asks(), +cs: Do.Asks(), -v: Wm.Wasm.Call, hc: {Do.Holds(cs) == False{} : Bool}, h: Ended(R.End.refused{}, s, ds, g, b, v)) -> Either<&2, &2, Early(g, b, Wm.Wasm.invoked(v, fx)), Refused(cs, Wm.Wasm.invoked(v, fx))>:
  match h:
    case Inl{x}:
      Inl{got.early(fx, g, b, v, x)}
    case Inr{x}:
      (+bs, x0) = x
      (+u, x1) = x0
      (e, _) = x1
      Inr{(hc, (Wm.Wasm.Instance{fx, Bo.With(s, bs), ds}, Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), v, Wm.Wasm.Call.out_of_stack{Bo.With(s, bs), ds}, e)))}

def refuse(+g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +cs: Do.Asks(), +hc: {R.Cfg.is_on(c) == True{} : Bool}, h: Do.Refuse(fx, c, b, cs)) -> Either<&2, &2, Early(g, b, Got(g, fx, c)), Refused(cs, Got(g, fx, c))>:
  (h1, h2) = h
  (+s, h3) = h2
  (+ds, h4) = h3
  refuse.of(g, b, fx, s, ds, cs, Ml.resume(g, 0n, fx, c), h1, ended(g, fx, c, R.End.refused{}, s, ds, b, {==}, hc, h4))

def trap.of(+g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +ds: Do.Asks(), +cs: Do.Asks(), -v: Wm.Wasm.Call, h: Ended(R.End.trap{}, s, ds, g, b, v)) ->
  Either<&2, &2, Early(g, b, Wm.Wasm.invoked(v, fx)), Either<&2, &2, Refused(cs, Wm.Wasm.invoked(v, fx)), Sigma<&2, &2, Wm.Wasm.Instance, i => {Wm.Wasm.invoked(v, fx) == Wm.Wasm.Invoked.trap{i} : Wm.Wasm.Invoked}>>>:
  match h:
    case Inl{x}:
      Inl{got.early(fx, g, b, v, x)}
    case Inr{x}:
      (+bs, x0) = x
      (+u, x1) = x0
      (e, _) = x1
      Inr{Inr{(Wm.Wasm.Instance{fx, Bo.With(s, bs), ds}, Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), v, Wm.Wasm.Call.trap{Bo.With(s, bs), ds}, e))}}

def trap(+g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +cs: Do.Asks(), +hc: {R.Cfg.is_on(c) == True{} : Bool}, h: Do.Trap(fx, c, b)) ->
  Either<&2, &2, Early(g, b, Got(g, fx, c)), Either<&2, &2, Refused(cs, Got(g, fx, c)), Sigma<&2, &2, Wm.Wasm.Instance, i => {Got(g, fx, c) == Wm.Wasm.Invoked.trap{i} : Wm.Wasm.Invoked}>>>:
  (+s, h1) = h
  (+ds, h2) = h1
  trap.of(g, b, fx, s, ds, cs, Ml.resume(g, 0n, fx, c), ended(g, fx, c, R.End.trap{}, s, ds, b, {==}, hc, h2))

def store.with(s: Nt.State, +o: Ms.Out, -gl: Pc.Values(), -mem: Ms.Two, -b: Cn.Bits()) -> {Bo.With(Do.Store(o, gl, mem, s), b) == Do.Store(Ms.Out.with(o, b), gl, mem, s) : Ex.Wasm.Store}:
  match s:
    case Nt.State{_, _, pages, _, oks}:
      Ms.st.with_bits(o, gl, pages, mem, oks, b)

def value.of(+w: Nt.Wd, +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +hi: U32, +lo: U32, +gl: Pc.Values(), +mem: Ms.Two, +ds: Do.Asks(), -v: Wm.Wasm.Call, ri: Re.Is(n, w, hi, lo), hg: Do.Glob(fx, n, gl, mem, s), hk: Do.Keeps(cs, ds),
  h: Ended(R.End.done{[S.I(lo)]}, Do.Store(o, gl, mem, s), ds, g, b, v)) -> Either<&2, &2, Early(g, b, Wm.Wasm.invoked(v, fx)), Either<&2, &2, Refused(cs, Wm.Wasm.invoked(v, fx)), Value(w, s, g, b, fx, o, n, cs, Wm.Wasm.invoked(v, fx))>>:
  match h:
    case Inl{x}:
      Inl{got.early(fx, g, b, v, x)}
    case Inr{x}:
      (+bs, x0) = x
      (+u, x1) = x0
      (e, x2) = x1
      (l1, l2) = x2
      +q = Ms.Out.with(o, bs)
      Inr{Inr{(hi, (lo, (gl, (mem, (ds, (u, (q, (Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), v, Wm.Wasm.Call.done{[S.I(lo)], Do.Store(q, gl, mem, s), ds, u},
        (%store.with(s, o, gl, mem, bs) : {v == Wm.Wasm.Call.done{[S.I(lo)], _, ds, u} : Wm.Wasm.Call}; e : {v == Wm.Wasm.Call.done{[S.I(lo)], Do.Store(q, gl, mem, s), ds, u} : Wm.Wasm.Call})), (ri, (hg, (hk, (Ms.tables.with(o, bs), (l1, l2)))))))))))))}}

def value(+w: Nt.Wd, +s: Nt.State, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +hc: {R.Cfg.is_on(c) == True{} : Bool}, h: Tc.Gives(fx, c, b, o, n, cs, w, s)) ->
  Either<&2, &2, Early(g, b, Got(g, fx, c)), Either<&2, &2, Refused(cs, Got(g, fx, c)), Value(w, s, g, b, fx, o, n, cs, Got(g, fx, c))>>:
  (+hi, h1) = h
  (+lo, h2) = h1
  (+gl, h3) = h2
  (+mem, h4) = h3
  (+ds, h5) = h4
  (ri, h6) = h5
  (hg, h7) = h6
  (hk, h8) = h7
  value.of(w, s, g, b, fx, o, n, cs, hi, lo, gl, mem, ds, Ml.resume(g, 0n, fx, c), ri, hg, hk, ended(g, fx, c, R.End.done{[S.I(lo)]}, Do.Store(o, gl, mem, s), ds, b, {==}, hc, h8))

def long.if(l: Bool, +k: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +cs: Do.Asks(), +el: {Nat.is_le(g, k) == l : Bool}, h: R.Long(k, fx, c)) -> Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, Got(g, fx, c)), {Got(g, fx, c) == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>:
  match l:
    case False{}:
      Inl{el}
    case True{}:
      Inr{Inr{Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), Ml.resume(g, 0n, fx, c), Wm.Wasm.Call.not_done{},
        Ml.not_done(g, fx, c, Ml.shorter(g, Nat.sub(k, g), fx, c, (%Equal.sym(Nat, Nat.add(g, Nat.sub(k, g)), k, K.le.sub(g, k, el)) : Ml.Long(_, fx, c); Bo.long(k, fx, c, h) : Ml.Long(Nat.add(g, Nat.sub(k, g)), fx, c))), 0n))}}

def both(-A: Data, -B: Data, -C: Data, h: Either<&2, &2, A, B>) -> Either<&2, &2, A, Either<&2, &2, B, C>>:
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{Inl{x}}

def late(-A: Data, -B: Data, -g: Nat, -b: Nat, -v: Wm.Wasm.Invoked, h: Either<&2, &2, Early(g, b, v), B>) -> Either<&2, &2, A, Either<&2, &2, B, {v == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>:
  match h:
    case Inl{x}:
      (e, _) = x
      Inr{Inr{e}}
    case Inr{x}:
      Inr{Inl{x}}

# the run from c, which is on
def seen(r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +hc: {R.Cfg.is_on(c) == True{} : Bool}, h: Tc.Gets(r, k, fx, c, b, o, n, cs)) -> Seen(r, k, g, b, fx, o, n, cs, Got(g, fx, c)):
  match r:
    case Nt.Res.ret{+w, +s}:
      match h:
        case Inl{x}:
          both(Early(g, b, Got(g, fx, c)), Refused(cs, Got(g, fx, c)), Value(w, s, g, b, fx, o, n, cs, Got(g, fx, c)), refuse(g, b, fx, c, cs, hc, x))
        case Inr{x}:
          value(w, s, g, b, fx, c, o, n, cs, hc, x)
    case Nt.Res.trap{}:
      match h:
        case Inl{x}:
          both(Early(g, b, Got(g, fx, c)), Refused(cs, Got(g, fx, c)), Sigma<&2, &2, Wm.Wasm.Instance, i => {Got(g, fx, c) == Wm.Wasm.Invoked.trap{i} : Wm.Wasm.Invoked}>, refuse(g, b, fx, c, cs, hc, x))
        case Inr{x}:
          trap(g, b, fx, c, cs, hc, x)
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          late({Nat.is_le(g, k) == False{} : Bool}, Refused(cs, Got(g, fx, c)), g, b, Got(g, fx, c), refuse(g, b, fx, c, cs, hc, x))
        case Inr{x}:
          long.if(Nat.is_le(g, k), k, g, fx, c, cs, {==}, x)

# The calls of the host
# ---------------------

# ds are the answers of cs that are left
def gets.before(r: Nt.Res, -k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, -n: Nu.Nums, +cs: Do.Asks(), +ds: Do.Asks(), p: Do.Keeps(cs, ds), h: Tc.Gets(r, k, fx, c, a, o, n, ds)) -> Tc.Gets(r, k, fx, c, a, o, n, cs):
  match r:
    case Nt.Res.ret{+w, +s}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          (+hi, h1) = x
          (+lo, h2) = h1
          (+gl, h3) = h2
          (+mem, h4) = h3
          (+es, h5) = h4
          (ri, h6) = h5
          (hg, h7) = h6
          (hk, h8) = h7
          Inr{(hi, (lo, (gl, (mem, (es, (ri, (hg, (Do.keeps.then(cs, ds, es, p, hk), h8))))))))}
    case Nt.Res.trap{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          Inr{x}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          Inr{x}

# the engine's answer to the call of the export with the code body and the locals vs
def begun(l: Bool, +r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +body: Tc.Instrs(), +vs: Pc.Values(), +s: Ex.Wasm.Store, +el: {Wm.Wasm.grants.call(cs, 1n) == l : Bool}, h: Tc.Gets(r, k, fx, Tc.Pos(List.drop(&2, Nat, cs, 1n), body, Nil{}, vs, s), b, o, n, List.drop(&2, Nat, cs, 1n))) ->
  Seen(r, k, g, b, fx, o, n, cs, Got(g, fx, R.Cfg.called(l, [Ca.Callee(body, vs)], s, List.drop(&2, Nat, cs, 1n)))):
  match l:
    case True{}:
      +cs1 = List.drop(&2, Nat, cs, 1n)
      seen(r, k, g, b, fx, Tc.Pos(cs1, body, Nil{}, vs, s), o, n, cs, {==}, gets.before(r, k, fx, Tc.Pos(cs1, body, Nil{}, vs, s), b, o, n, cs, cs1, Cl.next(cs), h))
    case False{}:
      seen.refused(r, k, g, b, fx, o, n, cs, Got(g, fx, R.Cfg.off{R.End.refused{}, s, List.drop(&2, Nat, cs, 1n)}), (Cl.small.if(Do.Holds(cs), cs, 1n, {==}, {==}, el), (Wm.Wasm.Instance{fx, s, List.drop(&2, Nat, cs, 1n)}, {==})))

# more than the steps of alloc, and of run, when a function has the fuel p
def Alloc.cost(+p: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  3n+Nat.add(Wl.Most(1n+p, fs, n), 2n)

def Run.cost(+p: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  5n+Nat.add(Wl.Most(1n+p, fs, n), 2n)

# a number, and an address of 8 bytes, as words
def is.num(+n: Nu.Nums, +k: Nat, h: {N.fits(Nms.n32(), k) == True{} : Bool}) -> Re.Is(n, Nt.Wd.num{k}, 0, U.U(k)):
  Re.own(n, Nt.Wd.num{k}, ((%Equal.sym(Bool, Nt.Nat.fits(k), True{}, Lm.fits.back(k, h)) : {Nt.Op.fit(_, Nt.Wd.num{k}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.num{k}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}), Unit{}))

def is.adr(+n: Nu.Nums, +a: Nat, +h: {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}) -> Re.Is(n, Nt.Wd.adr{a}, 0, U.U(Q.times2(3n, a))):
  +e = {Ei.small(a, h) : K.P2({U32.shrn(U.U(a), Nms.n29()) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32})}
  %K.p2.fst({U32.shrn(U.U(a), Nms.n29()) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, e) : Re.Is(n, Nt.Wd.adr{a}, _, U.U(Q.times2(3n, a)))
  %K.p2.snd({U32.shrn(U.U(a), Nms.n29()) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, e) : Re.Is(n, Nt.Wd.adr{a}, U32.shrn(U.U(a), Nms.n29()), _)
  Re.own(n, Nt.Wd.adr{a}, ((%Equal.sym(Bool, Nt.Nat.fits(a), True{}, Lm.fits.back(a, Ei.small.fits(a, h))) : {Nt.Op.fit(_, Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}), Unit{}))

# the word x of an argument
def El(x: U32) -> Fg.El:
  Fg.El.w{0, x}

def alloc.pre(+fx: Ex.Wasm.Fixed, +cs: Do.Asks(), +x: U32, +s: Ex.Wasm.Store, +b: Nat) -> R.Goes(fx, Tc.Pos(cs, C.As.code(Ho.Alloc.xs(), Nil{}), Nil{}, [S.I(x)], s), Tc.Before(Rt.Rt.alloc(), [El(x)], cs, [S.I(x)], s), 2n+b, b):
  +e = S.Env.top(Nil{}, cs)
  +k1 = {C.As.code([C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.alloc())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  +k2 = {C.As.code([C.As.call{U32.from_nat(Rt.Rt.alloc())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  R.then(fx, Tc.Pos(cs, C.As.code(Ho.Alloc.xs(), Nil{}), Nil{}, [S.I(x)], s), Tc.Pos(cs, k1, [S.I(x)], [S.I(x)], s), Tc.Before(Rt.Rt.alloc(), [El(x)], cs, [S.I(x)], s), 1n+b, b, S.get(fx, e, 0, S.I(x), k1, Nil{}, [S.I(x)], s, {==}),
    R.one(fx, Tc.Pos(cs, k1, [S.I(x)], [S.I(x)], s), Tc.Before(Rt.Rt.alloc(), [El(x)], cs, [S.I(x)], s), b, S.extend(fx, e, x, k2, Nil{}, [S.I(x)], s)))

def run.pre(+fx: Ex.Wasm.Fixed, +cs: Do.Asks(), +x: U32, +y: U32, +s: Ex.Wasm.Store, +b: Nat) -> R.Goes(fx, Tc.Pos(cs, C.As.code(Ho.Run.xs(), Nil{}), Nil{}, [S.I(x), S.I(y)], s), Tc.Before(Rt.Rt.run(), [El(x), El(y)], cs, [S.I(x), S.I(y)], s), 4n+b, b):
  +e = S.Env.top(Nil{}, cs)
  +ls = {[S.I(x), S.I(y)] : Pc.Values()}
  +k1 = {C.As.code([C.As.op{C.Op.extend{False{}}}, C.As.get{1}, C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.run())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  +k2 = {C.As.code([C.As.get{1}, C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.run())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  +k3 = {C.As.code([C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.run())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  +k4 = {C.As.code([C.As.call{U32.from_nat(Rt.Rt.run())}, C.As.op{C.Op.wrap{}}], Nil{}) : Tc.Instrs()}
  +v = S.V(H.W64(0, x))
  +fin = Tc.Before(Rt.Rt.run(), [El(x), El(y)], cs, ls, s)
  R.then(fx, Tc.Pos(cs, C.As.code(Ho.Run.xs(), Nil{}), Nil{}, ls, s), Tc.Pos(cs, k1, [S.I(x)], ls, s), fin, 3n+b, b, S.get(fx, e, 0, S.I(x), k1, Nil{}, ls, s, {==}),
    R.then(fx, Tc.Pos(cs, k1, [S.I(x)], ls, s), Tc.Pos(cs, k2, [v], ls, s), fin, 2n+b, b, S.extend(fx, e, x, k2, Nil{}, ls, s),
      R.then(fx, Tc.Pos(cs, k2, [v], ls, s), Tc.Pos(cs, k3, [S.I(y), v], ls, s), fin, 1n+b, b, S.get(fx, e, 1, S.I(y), k3, [v], ls, s, {==}),
        R.one(fx, Tc.Pos(cs, k3, [S.I(y), v], ls, s), fin, b, S.extend(fx, e, y, k4, [v], ls, s)))))

# the host asks for k bytes
def alloc(+p: Nat, +g: Nat, +k: Nat, +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Wl.World(fs, fx, o, n, fs, ds), +gb: Do.Glob(fx, n, gl, mem, s),
  +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, cal: Ic.Calls(p, fx, o, n, fs, ds)) ->
  Seen(Tc.Native(p, Rt.Rt.alloc(), [Nt.Wd.num{k}], s, fs), p, g, Alloc.cost(p, fs, n), fx, o, n, cs, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, Wm.Wasm.name.alloc(), [S.I(U.U(k))])):
  +st = Do.Store(o, gl, mem, s)
  +x = U.U(k)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, st, cs}, Wm.Wasm.name.alloc(), [S.I(x)]), Ho.Called(g, fx, Ho.Alloc.xs(), [S.I(x)], st, cs), Ho.alloc(g, fx, a, r, h, st, cs, x)) :
    Seen(Tc.Native(p, Rt.Rt.alloc(), [Nt.Wd.num{k}], s, fs), p, g, Alloc.cost(p, fs, n), fx, o, n, cs, _)
  begun(Wm.Wasm.grants.call(cs, 1n), Tc.Native(p, Rt.Rt.alloc(), [Nt.Wd.num{k}], s, fs), p, g, Alloc.cost(p, fs, n), fx, o, n, cs, C.As.code(Ho.Alloc.xs(), Nil{}), [S.I(x)], st, {==},
    Tc.export(p, Rt.Rt.alloc(), [Nt.Wd.num{k}], [El(x)], s, fs, ds, fx, o, n, gl, mem, cs1, [S.I(x)], Tc.Pos(cs1, C.As.code(Ho.Alloc.xs(), Nil{}), Nil{}, [S.I(x)], st), Alloc.cost(p, fs, n), w, (is.num(n, k, fk), Unit{}), gb,
      alloc.pre(fx, cs1, x, st, 1n+Nat.add(Wl.Most(1n+p, fs, n), 2n)), cal))

# the host runs the program with the k bytes at the word c
def run(+p: Nat, +g: Nat, +c: Nat, +k: Nat, +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Wl.World(fs, fx, o, n, fs, ds), +gb: Do.Glob(fx, n, gl, mem, s),
  +fc: {N.fits(Nms.n32(), Q.times2(3n, c)) == True{} : Bool}, +fk: {N.fits(Nms.n32(), k) == True{} : Bool}, cal: Ic.Calls(p, fx, o, n, fs, ds)) ->
  Seen(Tc.Native(p, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{k}], s, fs), p, g, Run.cost(p, fs, n), fx, o, n, cs, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, Wm.Wasm.name.run(), [S.I(U.U(Q.times2(3n, c))), S.I(U.U(k))])):
  +st = Do.Store(o, gl, mem, s)
  +x = U.U(Q.times2(3n, c))
  +y = U.U(k)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, st, cs}, Wm.Wasm.name.run(), [S.I(x), S.I(y)]), Ho.Called(g, fx, Ho.Run.xs(), [S.I(x), S.I(y)], st, cs), Ho.run(g, fx, a, r, h, st, cs, x, y)) :
    Seen(Tc.Native(p, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{k}], s, fs), p, g, Run.cost(p, fs, n), fx, o, n, cs, _)
  begun(Wm.Wasm.grants.call(cs, 1n), Tc.Native(p, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{k}], s, fs), p, g, Run.cost(p, fs, n), fx, o, n, cs, C.As.code(Ho.Run.xs(), Nil{}), [S.I(x), S.I(y)], st, {==},
    Tc.export(p, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{k}], [El(x), El(y)], s, fs, ds, fx, o, n, gl, mem, cs1, [S.I(x), S.I(y)], Tc.Pos(cs1, C.As.code(Ho.Run.xs(), Nil{}), Nil{}, [S.I(x), S.I(y)], st), Run.cost(p, fs, n), w, (is.adr(n, c, fc), (is.num(n, k, fk), Unit{})), gb,
      run.pre(fx, cs1, x, y, st, 1n+Nat.add(Wl.Most(1n+p, fs, n), 2n)), cal))
