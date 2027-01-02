# Facts about Wasm: memory.grow
# =============================
#
# Limit(lim) is the most pages that a memory gets on an engine of the page limit
# lim. A grow by n pages within it takes the engine's next answer.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./access.bend as A
import ../../../../Shared/proofs/sums.bend as U
import ./run.bend as R
import ./step.bend as S
import ./memstep.bend as Ms
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/split.bend as By

# Numbers
# -------

def low(+n: Nat) -> {Ex.Wasm.u32(N.from(64n, n)) == U.U(n) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Ex.Wasm.u32(N.from(64n, n)) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.low(32n, 32n, N.from(64n, n)), N.from(32n, n), N.low(n, 32n, 32n))

def wide(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {Ex.Wasm.w64(U.U(n)) == N.from(64n, n) : Word(64n)}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Ex.Wasm.w64(_) == N.from(64n, n) : Word(64n)}
  N.pad(n, 32n, 32n, h)

# The limit
# ---------

def Limit(lim: Word(64n)) -> Nat:
  U32.to_nat(Ex.Wasm.limit32(lim, None{}))

# a word of 64 bits that is no more than a number of 32 bits is one
def small(+w: Word(64n), +u: U32, h: {Nat.is_le(N.to(64n, w), U32.to_nat(u)) == True{} : Bool}) -> {U32.to_nat(Ex.Wasm.u32(w)) == N.to(64n, w) : Nat}:
  +n = N.to(64n, w)
  %Q.inc.to(64n, w) : {U32.to_nat(Ex.Wasm.u32(_)) == n : Nat}
  %Equal.sym(U32, Ex.Wasm.u32(N.from(64n, n)), U.U(n), low(n)) : {U32.to_nat(_) == n : Nat}
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.to_nat(_) == n : Nat}
  N.fits.eq(32n, n, N.fits.le(32n, n, U32.to_nat(u), h, Dou.fits.u32(u)))

def limit.number(+lim: Word(64n), u: U32, h: {Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))) == True{} : Bool}) -> {Nat.is_le(N.to(64n, lim), U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      %N.to.pad(32n, 32n, w) : {Nat.is_le(N.to(64n, lim), _) == True{} : Bool}
      %Q.cmp.to(64n, lim, Sd.Word.pad(32n, 32n, w)) : {Cmp.is_le(_) == True{} : Bool}
      h

# a memory gets no more pages than any may have
def limit.few(+lim: Word(64n)) -> A.Few(Limit(lim)):
  A.few.in(Limit(lim), (%{{==} : {U32.to_nat(Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), Ex.Wasm.u32(lim), 65536)) == Limit(lim) : Nat}} : {Nat.is_le(_, U32.to_nat(65536)) == True{} : Bool}; By.bool.of(Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), c => {Nat.is_le(U32.to_nat(Bool.pick(U32, c, Ex.Wasm.u32(lim), 65536)), U32.to_nat(65536)) == True{} : Bool}, +e => (%Equal.sym(Nat, U32.to_nat(Ex.Wasm.u32(lim)), N.to(64n, lim), small(lim, 65536, limit.number(lim, 65536, e))) : {Nat.is_le(_, U32.to_nat(65536)) == True{} : Bool}; limit.number(lim, 65536, e)), +e => K.le.refl(U32.to_nat(65536)))))

# n pages more than p pass neither 2^32 nor the limit l
def in(+n: Nat, +p: Nat, +l: U32, +hn: {N.fits(32n, n) == True{} : Bool}, +hp: {N.fits(32n, p) == True{} : Bool}) ->
  {Bool.and(U32.is_ge(U.U(Nat.add(n, p)), U.U(p)), U32.is_le(U.U(Nat.add(n, p)), l)) == Nat.is_le(Nat.add(n, p), U32.to_nat(l)) : Bool}:
  +a = Nat.add(n, p)
  %U.add(n, p) : {Bool.and(U32.is_ge(_, U.U(p)), U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(U.U(n), U.U(p)), U.U(p)), Bool.not(H.carry(U.U(n), U.U(p))), U.over(U.U(n), U.U(p))) : {Bool.and(_, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, H.carry(U.U(n), U.U(p)), Bool.not(N.fits(32n, a)), U.carry(n, p, hn, hp)) : {Bool.and(Bool.not(_), U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, Bool.not(Bool.not(N.fits(32n, a))), N.fits(32n, a), U.not.not(N.fits(32n, a))) : {Bool.and(_, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  By.bool.of(N.fits(32n, a), b => {Bool.and(b, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}, +e => {\{U32: +w => (%Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.is_le(_, U32{w}) == Nat.is_le(a, N.to(32n, w)) : Bool}; %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, a), w), Nat.cmp(N.to(32n, N.from(32n, a)), N.to(32n, w)), Q.cmp.to(32n, N.from(32n, a), w)) : {Cmp.is_le(_) == Nat.is_le(a, N.to(32n, w)) : Bool}; %Equal.sym(Nat, N.to(32n, N.from(32n, a)), a, N.fits.eq(32n, a, e)) : {Nat.is_le(_, N.to(32n, w)) == Nat.is_le(a, N.to(32n, w)) : Bool}; {==}); \{}} : @l2: U32 -> {U32.is_le(U.U(a), l2) == Nat.is_le(a, U32.to_nat(l2)) : Bool}}(l), +e => By.bool.of(Nat.is_le(a, U32.to_nat(l)), c => {False{} == c : Bool}, +g => Equal.trans(Bool, False{}, N.fits(32n, a), True{}, Equal.sym(Bool, N.fits(32n, a), False{}, e), N.fits.le(32n, a, U32.to_nat(l), g, Dou.fits.u32(l))), +g => {==}))

# The step
# --------

# what a grow by n pages does to the stack and the store. in: the pages are
# within the limit; ok: the engine grants them
def Grown(in: Bool, ok: Bool, st: List<&2, Sx.Wasm.Value>, o: Ms.Out, gs: List<&2, Sx.Wasm.Value>, n: Nat, +p: Nat, m: Ms.Two, gr: List<&2, Bool>) -> Ex.Wasm.Plain:
  match in ok:
    case True{} True{}:
      Ex.Wasm.Plain.ok{Con{Ms.Num(p), st}, Ms.St(o, gs, Nat.add(n, p), m, List.drop(&2, Bool, gr, 1n))}
    case True{} False{}:
      Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ms.St(o, gs, p, m, List.drop(&2, Bool, gr, 1n))}
    case False{} _:
      Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ms.St(o, gs, p, m, gr)}

# the result of a grow, then the code k
def Grown.at(e: S.Env, k: List<&2, Sx.Wasm.Instr>, ls: List<&2, Sx.Wasm.Value>, r: Ex.Wasm.Plain) -> R.Cfg:
  match r:
    case Ex.Wasm.Plain.ok{st, s}:
      S.At(e, k, st, ls, s)
    case Ex.Wasm.Plain.trap{s}:
      S.Env.traps(e, s)

def grown.step(-labels: List<&2, Ex.Wasm.Label>, -results: Nat, -callers: List<&2, Ex.Wasm.Frame>, -cs: List<&2, Nat>, -k: List<&2, Sx.Wasm.Instr>, -ls: List<&2, Sx.Wasm.Value>, r: Ex.Wasm.Plain) ->
  {R.Cfg.stepped(Ex.Wasm.step.plain(r, k, labels, results, ls), callers, cs) == Grown.at(S.Env{labels, results, callers, cs}, k, ls, r) : R.Cfg}:
  match r:
    case Ex.Wasm.Plain.ok{_, _}:
      {==}
    case Ex.Wasm.Plain.trap{_}:
      {==}

# memory.grow by n pages
def grow(+fx: Ex.Wasm.Fixed, e: S.Env, +o: Ms.Out, +gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Ms.Two, +gr: List<&2, Bool>, +n: Nat,
  -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +hn: {N.fits(32n, n) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{0}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))) ==
    Grown.at(e, k, ls, Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.trans(R.Cfg, R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{0}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))),
        R.Cfg.stepped(Ex.Wasm.step.plain(Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), k, labels, results, ls), callers, cs),
        Grown.at(e, k, ls, Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)),
        Equal.cong(Ex.Wasm.Plain, R.Cfg, r => R.Cfg.stepped(Ex.Wasm.step.plain(r, k, labels, results, ls), callers, cs),
          Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
          Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
          (+f = A.pages.fit(p, hp); +l = Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}); Equal.trans(Ex.Wasm.Plain, Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)), Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(64n, p)), l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)), Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), {\{Ms.Out: _ => _ => _ => _ => _ => {==}; \{}} : @o3: Ms.Out -> {Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Ms.Num(n), st}, Ms.St(o3, gs, p, m, gr)) == Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(64n, p)), Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}), None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o3, gs, p, m, gr)) : Ex.Wasm.Plain}}(o), (%Equal.sym(U32, Ex.Wasm.u32(N.from(64n, p)), U.U(p), low(p)) : {Ex.Wasm.grow32(0, _, l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; %Equal.sym(U32, U32.add(U.U(p), U.U(n)), U.U(Nat.add(n, p)), Equal.trans(U32, U32.add(U.U(p), U.U(n)), U32.add(U.U(n), U.U(p)), U.U(Nat.add(n, p)), U32.add_comm(U.U(p), U.U(n)), U.add(n, p))) : {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(Bool.and(U32.is_ge(_, U.U(p)), U32.is_le(_, l)), Ms.St(o, gs, p, m, gr)), 0, U.U(p), _, None{}, Ms.Two.b(m), st) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; %Equal.sym(Bool, Bool.and(U32.is_ge(U.U(Nat.add(n, p)), U.U(p)), U32.is_le(U.U(Nat.add(n, p)), l)), Nat.is_le(Nat.add(n, p), U32.to_nat(l)), in(n, p, l, hn, f)) : {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, Ms.St(o, gs, p, m, gr)), 0, U.U(p), U.U(Nat.add(n, p)), None{}, Ms.Two.b(m), st) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; {\{True: \{Nil: \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(p), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, Nil{}, bits}}, Ex.Wasm.w64(U.U(Nat.add(n, p))), N.from(64n, Nat.add(n, p)), wide(Nat.add(n, p), hn2({==}))); \{}}; \{Con: \{True: +rest => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(p), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, List.drop(&2, Bool, Con{True{}, rest}, 1n), bits}}, Ex.Wasm.w64(U.U(Nat.add(n, p))), N.from(64n, Nat.add(n, p)), wide(Nat.add(n, p), hn2({==}))); \{}}; \{False: +rest => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, List.drop(&2, Bool, Con{False{}, rest}, 1n), bits}}, Ex.Wasm.w64(U.U(p)), N.from(64n, p), wide(p, f)); \{}}; \{}}}; \{}}}; \{False: +gr0 => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, gr0, bits}}, Ex.Wasm.w64(U.U(p)), N.from(64n, p), wide(p, f)); \{}}; \{}}} : @in2: Bool -> @gr2: List<&2, Bool> -> @o2: Ms.Out -> @hn2: (@e2: {in2 == True{} : Bool} -> {N.fits(32n, Nat.add(n, p)) == True{} : Bool}) -> {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in2, Ms.St(o2, gs, p, m, gr2)), 0, U.U(p), U.U(Nat.add(n, p)), None{}, Ms.Two.b(m), st) == Grown(in2, Ex.Wasm.grants(gr2), st, o2, gs, n, p, m, gr2) : Ex.Wasm.Plain}}(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), gr, o, e3 => N.fits.le(32n, Nat.add(n, p), U32.to_nat(l), e3, Dou.fits.u32(l))) : {Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(64n, p)), l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain})))),
        grown.step(labels, results, callers, cs, k, ls, Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)))

# The second memory
# -----------------

def Far(in: Bool, ok: Bool, st: List<&2, Sx.Wasm.Value>, o: Ms.Out, gs: List<&2, Sx.Wasm.Value>, n: Nat, p: Nat, +m: Ms.Two, gr: List<&2, Bool>) -> Ex.Wasm.Plain:
  match in ok:
    case True{} True{}:
      Ex.Wasm.Plain.ok{Con{Ms.Num(Ms.Two.q(m)), st}, Ms.St(o, gs, p, Ms.Two{Ms.Two.b(m), Nat.add(n, Ms.Two.q(m)), Ms.Two.f(m)}, List.drop(&2, Bool, gr, 1n))}
    case True{} False{}:
      Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ms.St(o, gs, p, m, List.drop(&2, Bool, gr, 1n))}
    case False{} _:
      Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ms.St(o, gs, p, m, gr)}

def far_grow(+fx: Ex.Wasm.Fixed, e: S.Env, +o: Ms.Out, +gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Ms.Two, +gr: List<&2, Bool>, +n: Nat,
  -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(Ms.Two.q(m)), +hn: {N.fits(32n, n) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{1}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))) ==
    Grown.at(e, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.trans(R.Cfg, R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{1}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))),
        R.Cfg.stepped(Ex.Wasm.step.plain(Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), k, labels, results, ls), callers, cs),
        Grown.at(e, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)),
        Equal.cong(Ex.Wasm.Plain, R.Cfg, r => R.Cfg.stepped(Ex.Wasm.step.plain(r, k, labels, results, ls), callers, cs),
          Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
          Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
          (+f = A.pages.fit(Ms.Two.q(m), hp); +l = Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}); Equal.trans(Ex.Wasm.Plain, Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)), Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(64n, Ms.Two.q(m))), l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)), Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), {\{Ms.Out: _ => _ => _ => _ => _ => {==}; \{}} : @o3: Ms.Out -> {Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Ms.Num(n), st}, Ms.St(o3, gs, p, m, gr)) == Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(64n, Ms.Two.q(m))), Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}), None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o3, gs, p, m, gr)) : Ex.Wasm.Plain}}(o), (%Equal.sym(U32, Ex.Wasm.u32(N.from(64n, Ms.Two.q(m))), U.U(Ms.Two.q(m)), low(Ms.Two.q(m))) : {Ex.Wasm.grow32(1, _, l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; %Equal.sym(U32, U32.add(U.U(Ms.Two.q(m)), U.U(n)), U.U(Nat.add(n, Ms.Two.q(m))), Equal.trans(U32, U32.add(U.U(Ms.Two.q(m)), U.U(n)), U32.add(U.U(n), U.U(Ms.Two.q(m))), U.U(Nat.add(n, Ms.Two.q(m))), U32.add_comm(U.U(Ms.Two.q(m)), U.U(n)), U.add(n, Ms.Two.q(m)))) : {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(Bool.and(U32.is_ge(_, U.U(Ms.Two.q(m))), U32.is_le(_, l)), Ms.St(o, gs, p, m, gr)), 1, U.U(Ms.Two.q(m)), _, None{}, Ms.Two.f(m), st) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; %Equal.sym(Bool, Bool.and(U32.is_ge(U.U(Nat.add(n, Ms.Two.q(m))), U.U(Ms.Two.q(m))), U32.is_le(U.U(Nat.add(n, Ms.Two.q(m))), l)), Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), in(n, Ms.Two.q(m), l, hn, f)) : {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, Ms.St(o, gs, p, m, gr)), 1, U.U(Ms.Two.q(m)), U.U(Nat.add(n, Ms.Two.q(m))), None{}, Ms.Two.f(m), st) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}; {\{True: \{Nil: \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(Ms.Two.q(m)), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, Nil{}, bits}}, Ex.Wasm.w64(U.U(Nat.add(n, Ms.Two.q(m)))), N.from(64n, Nat.add(n, Ms.Two.q(m))), wide(Nat.add(n, Ms.Two.q(m)), hn2({==}))); \{}}; \{Con: \{True: +rest => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(Ms.Two.q(m)), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, List.drop(&2, Bool, Con{True{}, rest}, 1n), bits}}, Ex.Wasm.w64(U.U(Nat.add(n, Ms.Two.q(m)))), N.from(64n, Nat.add(n, Ms.Two.q(m))), wide(Nat.add(n, Ms.Two.q(m)), hn2({==}))); \{}}; \{False: +rest => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, List.drop(&2, Bool, Con{False{}, rest}, 1n), bits}}, Ex.Wasm.w64(U.U(Ms.Two.q(m))), N.from(64n, Ms.Two.q(m)), wide(Ms.Two.q(m), f)); \{}}; \{}}}; \{}}}; \{False: +gr0 => \{Ms.Out: +ts => +es => +ds => +xs => +bits => hn2 => Equal.cong(Word(64n), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, gr0, bits}}, Ex.Wasm.w64(U.U(Ms.Two.q(m))), N.from(64n, Ms.Two.q(m)), wide(Ms.Two.q(m), f)); \{}}; \{}}} : @in2: Bool -> @gr2: List<&2, Bool> -> @o2: Ms.Out -> @hn2: (@e2: {in2 == True{} : Bool} -> {N.fits(32n, Nat.add(n, Ms.Two.q(m))) == True{} : Bool}) -> {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in2, Ms.St(o2, gs, p, m, gr2)), 1, U.U(Ms.Two.q(m)), U.U(Nat.add(n, Ms.Two.q(m))), None{}, Ms.Two.f(m), st) == Far(in2, Ex.Wasm.grants(gr2), st, o2, gs, n, p, m, gr2) : Ex.Wasm.Plain}}(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), gr, o, e3 => N.fits.le(32n, Nat.add(n, Ms.Two.q(m)), U32.to_nat(l), e3, Dou.fits.u32(l))) : {Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(64n, Ms.Two.q(m))), l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain})))),
        grown.step(labels, results, callers, cs, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)))
