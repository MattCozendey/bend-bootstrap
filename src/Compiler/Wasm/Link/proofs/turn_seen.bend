# Link: what the host gets of a call
# ==================================
#
# Seen: what the host gets of a call with the fuel g, when Native says r of it with the
# fuel k. b is more than the steps that the call takes. alloc, run: the calls of the host.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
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
import ../../../../Shared/proofs/split.bend as By

# What the host gets
# ------------------

# the call does not end with the fuel g
def Early(+g: Nat, +b: Nat, -v: Wm.Wasm.Invoked) -> Data:
  K.P2({v == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}, K.Yes(Nat.is_lt(g, b)))

# the engine, with the answers cs, refuses a call that a program may need
def Refused(+cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  K.P2(K.No(Do.Holds(cs)), Sigma<&2, &2, Wm.Wasm.Instance, i => {v == Wm.Wasm.Invoked.out_of_stack{i} : Wm.Wasm.Invoked}>)

# the instance after a call has the tables of the one before
def Same(-o: Ms.Out, -q: Ms.Out) -> Data:
  {Ms.Out.tables(q) == Ms.Out.tables(o) : List<&2, Ex.Wasm.Tab>}

# the low half of the word w, and the instance in the state s
def Value(+w: Nt.Wd, +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), ds => Sigma<&2, &2, Nat, used => Sigma<&2, &2, Ms.Out, q =>
    K.P2({v == Wm.Wasm.Invoked.values{[S.I(lo)], Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds}, used} : Wm.Wasm.Invoked},
      K.P2(Re.Is(n, w, hi, lo), K.P2(Do.Glob(fx, n, gl, mem, s), K.P2(Do.Keeps(cs, ds), K.P2(Same(o, q), K.P2(K.Yes(Nat.is_le(used, g)), K.Yes(Nat.is_le(used, b))))))))>>>>>>>

def Seen(r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -v: Wm.Wasm.Invoked) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      Either<&2, &2, Early(g, b, v), Either<&2, &2, Refused(cs, v), Value(w, s, g, b, fx, o, n, cs, v)>>
    case Nt.Res.trap{}:
      Either<&2, &2, Early(g, b, v), Either<&2, &2, Refused(cs, v), Sigma<&2, &2, Wm.Wasm.Instance, i => {v == Wm.Wasm.Invoked.trap{i} : Wm.Wasm.Invoked}>>>
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      Either<&2, &2, K.No(Nat.is_le(g, k)), Either<&2, &2, Refused(cs, v), {v == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>

# Fuel
# ----

# a run that ends within a steps, with the fuel g
def Ended(-e: R.End, -s: Ex.Wasm.Store, -ds: Do.Asks(), +g: Nat, +a: Nat, -v: Wm.Wasm.Call) -> Data:
  Either<&2, &2, K.P2({v == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, K.Yes(Nat.is_lt(g, a))),
    Sigma<&2, &2, Cn.Bits(), b => Sigma<&2, &2, Nat, u => K.P2({v == Ml.End.call(e, Bo.With(s, b), ds, u) : Wm.Wasm.Call}, K.P2(K.Yes(Nat.is_le(u, g)), K.Yes(Nat.is_le(u, a))))>>>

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
def ended(+g: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +ds: Do.Asks(), +a: Nat, ho: K.Yes(Bo.End.ours(e)), +hc: K.Yes(R.Cfg.is_on(c)), p: R.Goes(fx, c, R.Cfg.off{e, s, ds}, a, 0n)) -> Ended(e, s, ds, g, a, Ml.resume(g, 0n, fx, c)):
  ended.of(g, fx, c, e, s, ds, a, ho, R.ends(fx, c, e, s, ds, a, 0n, hc, p))

# What the run gives
# ------------------

# the host's view of a run from c with the fuel g
def Got(g: Nat, +fx: Ex.Wasm.Fixed, c: R.Cfg) -> Wm.Wasm.Invoked:
  Wm.Wasm.invoked(Ml.resume(g, 0n, fx, c), fx)

def got.early(-fx: Ex.Wasm.Fixed, +g: Nat, +b: Nat, -v: Wm.Wasm.Call, h: K.P2({v == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, K.Yes(Nat.is_lt(g, b)))) -> Early(g, b, Wm.Wasm.invoked(v, fx)):
  (e, l) = h
  (Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, x => Wm.Wasm.invoked(x, fx), v, Wm.Wasm.Call.not_done{}, e), l)

def refuse(+g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +cs: Do.Asks(), +hc: K.Yes(R.Cfg.is_on(c)), h: Do.Refuse(fx, c, b, cs)) -> Either<&2, &2, Early(g, b, Got(g, fx, c)), Refused(cs, Got(g, fx, c))>:
  (h1, h2) = h
  (+s, h3) = h2
  (+ds, h4) = h3
  -t1 = Ml.resume(g, 0n, fx, c)
  -t2 = Wm.Wasm.invoked(t1, fx)
  {\{Inl: x => Inl{got.early(fx, g, b, t1, x)}; \{Inr: \{Tuple: bs => \{Tuple: u => \{Tuple: e => _ => Inr{(h1, (Wm.Wasm.Instance{fx, Bo.With(s, bs), ds}, (%e : {t2 == Wm.Wasm.invoked(_, fx) : Wm.Wasm.Invoked}; {==})))}; \{}}; \{}}; \{}}; \{}}} : @h5: Ended(R.End.refused{}, s, ds, g, b, t1) -> Either<&2, &2, Early(g, b, t2), Refused(cs, t2)>}(ended(g, fx, c, R.End.refused{}, s, ds, b, {==}, hc, h4))

def value(+w: Nt.Wd, +s: Nt.State, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +hc: K.Yes(R.Cfg.is_on(c)), h: Tc.Gives(fx, c, b, o, n, cs, w, s)) ->
  Either<&2, &2, Early(g, b, Got(g, fx, c)), Either<&2, &2, Refused(cs, Got(g, fx, c)), Value(w, s, g, b, fx, o, n, cs, Got(g, fx, c))>>:
  (+hi, h1) = h
  (+lo, h2) = h1
  (+gl, h3) = h2
  (+mem, h4) = h3
  (+ds, h5) = h4
  (ri, h6) = h5
  (hg, h7) = h6
  (hk, h8) = h7
  -t1 = Ml.resume(g, 0n, fx, c)
  -t2 = Wm.Wasm.invoked(t1, fx)
  {\{Inl: x => Inl{got.early(fx, g, b, t1, x)}; \{Inr: \{Tuple: +bs => \{Tuple: +u => \{Tuple: e => \{Tuple: l1 => l2 => (+q = Ms.Out.with(o, bs); -t3: Wm.Wasm.Call = Wm.Wasm.Call.done{[S.I(lo)], Do.Store(q, gl, mem, s), ds, u}; Inr{Inr{(hi, (lo, (gl, (mem, (ds, (u, (q, (Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), t1, t3, (%{\{Nt.State: _ => _ => pages => _ => oks => Ms.st.with_bits(o, gl, pages, mem, oks, bs); \{}} : @s2: Nt.State -> {Bo.With(Do.Store(o, gl, mem, s2), bs) == Do.Store(Ms.Out.with(o, bs), gl, mem, s2) : Ex.Wasm.Store}}(s) : {t1 == Wm.Wasm.Call.done{[S.I(lo)], _, ds, u} : Wm.Wasm.Call}; e : {t1 == t3 : Wm.Wasm.Call})), (ri, (hg, (hk, (Ms.tables.with(o, bs), (l1, l2)))))))))))))}}); \{}}; \{}}; \{}}; \{}}; \{}}} : @h9: Ended(R.End.done{[S.I(lo)]}, Do.Store(o, gl, mem, s), ds, g, b, t1) -> Either<&2, &2, Early(g, b, t2), Either<&2, &2, Refused(cs, t2), Value(w, s, g, b, fx, o, n, cs, t2)>>}(ended(g, fx, c, R.End.done{[S.I(lo)]}, Do.Store(o, gl, mem, s), ds, b, {==}, hc, h8))

def both(-A: Data, -B: Data, -C: Data, h: Either<&2, &2, A, B>) -> Either<&2, &2, A, Either<&2, &2, B, C>>:
  match h:
    case Inl{_}:
      h
    case Inr{x}:
      Inr{Inl{x}}

# the run from c, which is on
def seen(r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +hc: K.Yes(R.Cfg.is_on(c)), h: Tc.Gets(r, k, fx, c, b, o, n, cs)) -> Seen(r, k, g, b, fx, o, n, cs, Got(g, fx, c)):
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
          (+s2, h1) = x
          (+ds, h2) = h1
          -t1 = Wm.Wasm.invoked(Ml.resume(g, 0n, fx, c), fx)
          {\{Inl: x2 => Inl{got.early(fx, g, b, Ml.resume(g, 0n, fx, c), x2)}; \{Inr: \{Tuple: bs => \{Tuple: u => \{Tuple: e => _ => Inr{Inr{(Wm.Wasm.Instance{fx, Bo.With(s2, bs), ds}, (%e : {t1 == Wm.Wasm.invoked(_, fx) : Wm.Wasm.Invoked}; {==}))}}; \{}}; \{}}; \{}}; \{}}} : @h3: Ended(R.End.trap{}, s2, ds, g, b, Ml.resume(g, 0n, fx, c)) -> Either<&2, &2, Early(g, b, t1), Either<&2, &2, Refused(cs, t1), Sigma<&2, &2, Wm.Wasm.Instance, i3 => {t1 == Wm.Wasm.Invoked.trap{i3} : Wm.Wasm.Invoked}>>>}(ended(g, fx, c, R.End.trap{}, s2, ds, b, {==}, hc, h2))
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          {\{Inl: \{Tuple: e2 => _ => Inr{Inr{e2}}; \{}}; \{Inr: x3 => Inr{Inl{x3}}; \{}}} : @h4: Either<&2, &2, Early(g, b, Got(g, fx, c)), Refused(cs, Got(g, fx, c))> -> Either<&2, &2, K.No(Nat.is_le(g, k)), Either<&2, &2, Refused(cs, Got(g, fx, c)), {Got(g, fx, c) == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>}(refuse(g, b, fx, c, cs, hc, x))
        case Inr{x}:
          By.bool.of(Nat.is_le(g, k), l => Either<&2, &2, K.No(Nat.is_le(g, k)), Either<&2, &2, Refused(cs, Got(g, fx, c)), {Got(g, fx, c) == Wm.Wasm.Invoked.not_done{} : Wm.Wasm.Invoked}>>, +el => Inr{Inr{Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, y => Wm.Wasm.invoked(y, fx), Ml.resume(g, 0n, fx, c), Wm.Wasm.Call.not_done{}, Ml.not_done(g, fx, c, Ml.shorter(g, Nat.sub(k, g), fx, c, (%Equal.sym(Nat, Nat.add(g, Nat.sub(k, g)), k, K.le.sub(g, k, el)) : Ml.Long(_, fx, c); Bo.long(k, fx, c, x) : Ml.Long(Nat.add(g, Nat.sub(k, g)), fx, c))), 0n))}}, el => Inl{el})

# the engine's answer to the call of the export with the code body and the locals vs
def begun(l: Bool, +r: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +body: Tc.Instrs(), +vs: Pc.Values(), +s: Ex.Wasm.Store, +el: {Wm.Wasm.grants.call(cs, 1n) == l : Bool}, h: Tc.Gets(r, k, fx, Tc.Pos(List.drop(&2, Nat, cs, 1n), body, Nil{}, vs, s), b, o, n, List.drop(&2, Nat, cs, 1n))) ->
  Seen(r, k, g, b, fx, o, n, cs, Got(g, fx, R.Cfg.called(l, [Ca.Callee(body, vs)], s, List.drop(&2, Nat, cs, 1n)))):
  match l:
    case True{}:
      +cs1 = List.drop(&2, Nat, cs, 1n)
      +t1 = Tc.Pos(cs1, body, Nil{}, vs, s)
      seen(r, k, g, b, fx, t1, o, n, cs, {==}, {\{Nt.Res.ret: _ => _ => \{Inl: x => Inl{Do.refuse.before(fx, t1, b, cs, cs1, Cl.next(cs), x)}; \{Inr: \{Tuple: hi => \{Tuple: lo => \{Tuple: gl => \{Tuple: mem => \{Tuple: +es => \{Tuple: ri => \{Tuple: hg => \{Tuple: hk => h8 => Inr{(hi, (lo, (gl, (mem, (es, (ri, (hg, (Do.keeps.then(cs, cs1, es, Cl.next(cs), hk), h8))))))))}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{Nt.Res.trap: \{Inl: x => Inl{Do.refuse.before(fx, t1, b, cs, cs1, Cl.next(cs), x)}; \{Inr: w943 => Inr{w943}; \{}}}; \{Nt.Res.wrong: h9 => Unit{}; \{Nt.Res.more: \{Inl: x => Inl{Do.refuse.before(fx, t1, b, cs, cs1, Cl.next(cs), x)}; \{Inr: w944 => Inr{w944}; \{}}}; \{}}}}} : @r2: Nt.Res -> @h9: Tc.Gets(r2, k, fx, t1, b, o, n, cs1) -> Tc.Gets(r2, k, fx, t1, b, o, n, cs)}(r, h))
    case False{}:
      match r:
        case Nt.Res.ret{_, _}:
          Inr{Inl{(Cl.small.if(Do.Holds(cs), cs, 1n, {==}, {==}, el), (Wm.Wasm.Instance{fx, s, List.drop(&2, Nat, cs, 1n)}, {==}))}}
        case Nt.Res.trap{}:
          Inr{Inl{(Cl.small.if(Do.Holds(cs), cs, 1n, {==}, {==}, el), (Wm.Wasm.Instance{fx, s, List.drop(&2, Nat, cs, 1n)}, {==}))}}
        case Nt.Res.wrong{}:
          Unit{}
        case Nt.Res.more{}:
          Inr{Inl{(Cl.small.if(Do.Holds(cs), cs, 1n, {==}, {==}, el), (Wm.Wasm.Instance{fx, s, List.drop(&2, Nat, cs, 1n)}, {==}))}}

# more than the steps of alloc, and of run, when a function has the fuel p
def Alloc.cost(+p: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  3n+Nat.add(Wl.Most(1n+p, fs, n), 2n)

def Run.cost(+p: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  5n+Nat.add(Wl.Most(1n+p, fs, n), 2n)

# a number, and an address of 8 bytes, as words
def is.num(+n: Nu.Nums, +k: Nat, h: K.Yes(N.fits(32n, k))) -> Re.Is(n, Nt.Wd.num{k}, 0, U.U(k)):
  Re.own(n, Nt.Wd.num{k}, ((%Equal.sym(Bool, Nt.Nat.fits(k), True{}, Lm.fits.back(k, h)) : {Nt.Op.fit(_, Nt.Wd.num{k}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.num{k}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}), Unit{}))

def is.adr(+n: Nu.Nums, +a: Nat, +h: Q.Yes.fits(a)) -> Re.Is(n, Nt.Wd.adr{a}, 0, U.U(Q.times2(3n, a))):
  -t2 = U.U(Q.times2(3n, a))
  -t1 = U32.shrn(U.U(a), 29n)
  +e = {Ei.small(a, h) : K.P2({t1 == 0 : U32}, {U32.shln(U.U(a), 3n) == t2 : U32})}
  %K.p2.fst({t1 == 0 : U32}, {U32.shln(U.U(a), 3n) == t2 : U32}, e) : Re.Is(n, Nt.Wd.adr{a}, _, t2)
  %K.p2.snd({t1 == 0 : U32}, {U32.shln(U.U(a), 3n) == t2 : U32}, e) : Re.Is(n, Nt.Wd.adr{a}, t1, _)
  Re.own(n, Nt.Wd.adr{a}, ((%Equal.sym(Bool, Nt.Nat.fits(a), True{}, Lm.fits.back(a, Ei.small.fits(a, h))) : {Nt.Op.fit(_, Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}), Unit{}))

# the word x of an argument
def El(x: U32) -> Fg.El:
  Fg.El.w{0, x}
