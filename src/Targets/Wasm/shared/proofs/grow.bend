# Facts about Wasm: memory.grow
# =============================
#
# Limit(lim) is the most pages that a memory gets on an engine of the page limit
# lim. A grow by n pages within it takes the engine's next answer.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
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
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/nums.bend as Nu

# Numbers
# -------

def low(+n: Nat) -> {Ex.Wasm.u32(N.from(Nu.n64(), n)) == U.U(n) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Ex.Wasm.u32(N.from(Nu.n64(), n)) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.low(Nu.n32(), Nu.n32(), N.from(Nu.n64(), n)), N.from(Nu.n32(), n), N.low(n, Nu.n32(), Nu.n32()))

def wide(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Ex.Wasm.w64(U.U(n)) == N.from(Nu.n64(), n) : Word(Nu.n64())}:
  %Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Ex.Wasm.w64(_) == N.from(Nu.n64(), n) : Word(Nu.n64())}
  N.pad(n, Nu.n32(), Nu.n32(), h)

# The limit
# ---------

def Limit(lim: Word(Nu.n64())) -> Nat:
  U32.to_nat(Ex.Wasm.limit32(lim, None{}))

# a word of 64 bits that is no more than a number of 32 bits is one
def small(+w: Word(Nu.n64()), +u: U32, h: {Nat.is_le(N.to(Nu.n64(), w), U32.to_nat(u)) == True{} : Bool}) -> {U32.to_nat(Ex.Wasm.u32(w)) == N.to(Nu.n64(), w) : Nat}:
  +n = N.to(Nu.n64(), w)
  %Q.inc.to(Nu.n64(), w) : {U32.to_nat(Ex.Wasm.u32(_)) == n : Nat}
  %Equal.sym(U32, Ex.Wasm.u32(N.from(Nu.n64(), n)), U.U(n), low(n)) : {U32.to_nat(_) == n : Nat}
  %Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.to_nat(_) == n : Nat}
  N.fits.eq(Nu.n32(), n, N.fits.le(Nu.n32(), n, U32.to_nat(u), h, Dou.fits.u32(u)))

def limit.number(+lim: Word(Nu.n64()), u: U32, h: {Cmp.is_le(Word.cmp(Nu.n64(), lim, Ex.Wasm.w64(u))) == True{} : Bool}) -> {Nat.is_le(N.to(Nu.n64(), lim), U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      %N.to.pad(Nu.n32(), Nu.n32(), w) : {Nat.is_le(N.to(Nu.n64(), lim), _) == True{} : Bool}
      %Q.cmp.to(Nu.n64(), lim, Sd.Word.pad(Nu.n32(), Nu.n32(), w)) : {Cmp.is_le(_) == True{} : Bool}
      h

def pick.le(c: Bool, +lim: Word(Nu.n64()), +u: U32, +e: {Cmp.is_le(Word.cmp(Nu.n64(), lim, Ex.Wasm.w64(u))) == c : Bool}) -> {Nat.is_le(U32.to_nat(Bool.pick(U32, c, Ex.Wasm.u32(lim), u)), U32.to_nat(u)) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(Ex.Wasm.u32(lim)), N.to(Nu.n64(), lim), small(lim, u, limit.number(lim, u, e))) : {Nat.is_le(_, U32.to_nat(u)) == True{} : Bool}
      limit.number(lim, u, e)
    case False{}:
      K.le.refl(U32.to_nat(u))

def limit.pick(+lim: Word(Nu.n64())) -> {U32.to_nat(Bool.pick(U32, Cmp.is_le(Word.cmp(Nu.n64(), lim, Ex.Wasm.w64(65536))), Ex.Wasm.u32(lim), 65536)) == Limit(lim) : Nat}:
  {==}

# a memory gets no more pages than any may have
def limit.few(+lim: Word(Nu.n64())) -> A.Few(Limit(lim)):
  A.few.in(Limit(lim), (%limit.pick(lim) : {Nat.is_le(_, U32.to_nat(65536)) == True{} : Bool}; pick.le(Cmp.is_le(Word.cmp(Nu.n64(), lim, Ex.Wasm.w64(65536))), lim, 65536, {==})))

# Within the limit
# ----------------

def fits.not(+a: Nat, +m: Nat, +hm: {N.fits(Nu.n32(), m) == True{} : Bool}, +e: {N.fits(Nu.n32(), a) == False{} : Bool}, c: Bool, +g: {Nat.is_le(a, m) == c : Bool}) -> {False{} == c : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, False{}, N.fits(Nu.n32(), a), True{}, Equal.sym(Bool, N.fits(Nu.n32(), a), False{}, e), N.fits.le(Nu.n32(), a, m, g, hm))

def le.word(+a: Nat, l: U32, +h: {N.fits(Nu.n32(), a) == True{} : Bool}) -> {U32.is_le(U.U(a), l) == Nat.is_le(a, U32.to_nat(l)) : Bool}:
  match l:
    case U32{+w}:
      %Equal.sym(U32, U.U(a), U32{N.from(Nu.n32(), a)}, N.u32.from(a)) : {U32.is_le(_, U32{w}) == Nat.is_le(a, N.to(Nu.n32(), w)) : Bool}
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), N.from(Nu.n32(), a), w), Nat.cmp(N.to(Nu.n32(), N.from(Nu.n32(), a)), N.to(Nu.n32(), w)), Q.cmp.to(Nu.n32(), N.from(Nu.n32(), a), w)) : {Cmp.is_le(_) == Nat.is_le(a, N.to(Nu.n32(), w)) : Bool}
      %Equal.sym(Nat, N.to(Nu.n32(), N.from(Nu.n32(), a)), a, N.fits.eq(Nu.n32(), a, h)) : {Nat.is_le(_, N.to(Nu.n32(), w)) == Nat.is_le(a, N.to(Nu.n32(), w)) : Bool}
      {==}

def in.of(+a: Nat, +l: U32, b: Bool, +e: {N.fits(Nu.n32(), a) == b : Bool}) -> {Bool.and(b, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}:
  match b:
    case True{}:
      le.word(a, l, e)
    case False{}:
      fits.not(a, U32.to_nat(l), Dou.fits.u32(l), e, Nat.is_le(a, U32.to_nat(l)), {==})

# n pages more than p pass neither 2^32 nor the limit l
def in(+n: Nat, +p: Nat, +l: U32, +hn: {N.fits(Nu.n32(), n) == True{} : Bool}, +hp: {N.fits(Nu.n32(), p) == True{} : Bool}) ->
  {Bool.and(U32.is_ge(U.U(Nat.add(n, p)), U.U(p)), U32.is_le(U.U(Nat.add(n, p)), l)) == Nat.is_le(Nat.add(n, p), U32.to_nat(l)) : Bool}:
  +a = Nat.add(n, p)
  %U.add(n, p) : {Bool.and(U32.is_ge(_, U.U(p)), U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(U.U(n), U.U(p)), U.U(p)), Bool.not(H.carry(U.U(n), U.U(p))), U.over(U.U(n), U.U(p))) : {Bool.and(_, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, H.carry(U.U(n), U.U(p)), Bool.not(N.fits(Nu.n32(), a)), U.carry(n, p, hn, hp)) : {Bool.and(Bool.not(_), U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  %Equal.sym(Bool, Bool.not(Bool.not(N.fits(Nu.n32(), a))), N.fits(Nu.n32(), a), Bo.not.not(N.fits(Nu.n32(), a))) : {Bool.and(_, U32.is_le(U.U(a), l)) == Nat.is_le(a, U32.to_nat(l)) : Bool}
  in.of(a, l, N.fits(Nu.n32(), a), {==})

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

def grown.of(in: Bool, gr: List<&2, Bool>, -st: List<&2, Sx.Wasm.Value>, o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, +n: Nat, +p: Nat, +m: Ms.Two,
  +hp: {N.fits(Nu.n32(), p) == True{} : Bool}, hn: @e: {in == True{} : Bool} -> {N.fits(Nu.n32(), Nat.add(n, p)) == True{} : Bool}) ->
  {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in, Ms.St(o, gs, p, m, gr)), 0, U.U(p), U.U(Nat.add(n, p)), None{}, Ms.Two.b(m), st) == Grown(in, Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}:
  match in gr o:
    case True{} Nil{} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(p), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, Nil{}, bits}},
        Ex.Wasm.w64(U.U(Nat.add(n, p))), N.from(Nu.n64(), Nat.add(n, p)), wide(Nat.add(n, p), hn({==})))
    case True{} Con{True{}, +rest} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(p), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, List.drop(&2, Bool, Con{True{}, rest}, 1n), bits}},
        Ex.Wasm.w64(U.U(Nat.add(n, p))), N.from(Nu.n64(), Nat.add(n, p)), wide(Nat.add(n, p), hn({==})))
    case True{} Con{False{}, +rest} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, List.drop(&2, Bool, Con{False{}, rest}, 1n), bits}},
        Ex.Wasm.w64(U.U(p)), N.from(Nu.n64(), p), wide(p, hp))
    case False{} +gr0 Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.b(m)}, A.Pages(Ms.Two.q(m), Ms.Two.f(m))], gs, es, ds, xs, gr0, bits}},
        Ex.Wasm.w64(U.U(p)), N.from(Nu.n64(), p), wide(p, hp))

def begin(+lim: Word(Nu.n64()), o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, +m: Ms.Two, -gr: List<&2, Bool>, -n: Nat, -st: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.exec.memory_grow(lim, 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)) ==
    Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(Nu.n64(), p)), Ex.Wasm.limit32(lim, None{}), None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) : Ex.Wasm.Plain}:
  match o:
    case Ms.Out{_, _, _, _, _}:
      {==}

def exec.grow(+lim: Word(Nu.n64()), +o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Ms.Two, +gr: List<&2, Bool>, +n: Nat, -st: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +hn: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {Ex.Wasm.exec.memory_grow(lim, 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)) == Grown(Nat.is_le(Nat.add(n, p), Limit(lim)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}:
  +f = A.pages.fit(p, hp)
  +l = Ex.Wasm.limit32(lim, None{})
  Equal.trans(Ex.Wasm.Plain, Ex.Wasm.exec.memory_grow(lim, 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
    Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(Nu.n64(), p)), l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)),
    Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
    begin(lim, o, gs, p, m, gr, n, st),
    (%Equal.sym(U32, Ex.Wasm.u32(N.from(Nu.n64(), p)), U.U(p), low(p)) : {Ex.Wasm.grow32(0, _, l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     %Equal.sym(U32, U32.add(U.U(p), U.U(n)), U.U(Nat.add(n, p)), Equal.trans(U32, U32.add(U.U(p), U.U(n)), U32.add(U.U(n), U.U(p)), U.U(Nat.add(n, p)), U32.add_comm(U.U(p), U.U(n)), U.add(n, p))) :
       {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(Bool.and(U32.is_ge(_, U.U(p)), U32.is_le(_, l)), Ms.St(o, gs, p, m, gr)), 0, U.U(p), _, None{}, Ms.Two.b(m), st) ==
         Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     %Equal.sym(Bool, Bool.and(U32.is_ge(U.U(Nat.add(n, p)), U.U(p)), U32.is_le(U.U(Nat.add(n, p)), l)), Nat.is_le(Nat.add(n, p), U32.to_nat(l)), in(n, p, l, hn, f)) :
       {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, Ms.St(o, gs, p, m, gr)), 0, U.U(p), U.U(Nat.add(n, p)), None{}, Ms.Two.b(m), st) ==
         Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     grown.of(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), gr, st, o, gs, n, p, m, f, e => N.fits.le(Nu.n32(), Nat.add(n, p), U32.to_nat(l), e, Dou.fits.u32(l)))
     : {Ex.Wasm.grow32(0, Ex.Wasm.u32(N.from(Nu.n64(), p)), l, None{}, Ms.Two.b(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Grown(Nat.is_le(Nat.add(n, p), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}))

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
  -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +hn: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{0}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))) ==
    Grown.at(e, k, ls, Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.trans(R.Cfg, R.Cfg.step(fx, S.At(S.Env{labels, results, callers, cs}, Con{Sx.Wasm.Instr.memory_grow{0}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))),
        R.Cfg.stepped(Ex.Wasm.step.plain(Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), k, labels, results, ls), callers, cs),
        Grown.at(S.Env{labels, results, callers, cs}, k, ls, Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)),
        Equal.cong(Ex.Wasm.Plain, R.Cfg, r => R.Cfg.stepped(Ex.Wasm.step.plain(r, k, labels, results, ls), callers, cs),
          Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
          Grown(Nat.is_le(Nat.add(n, p), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
          exec.grow(Ex.Wasm.Fixed.pages(fx), o, gs, p, m, gr, n, st, hp, hn)),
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

def far.of(in: Bool, gr: List<&2, Bool>, -st: List<&2, Sx.Wasm.Value>, o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, +n: Nat, +p: Nat, +m: Ms.Two,
  +hp: {N.fits(Nu.n32(), Ms.Two.q(m)) == True{} : Bool}, hn: @e: {in == True{} : Bool} -> {N.fits(Nu.n32(), Nat.add(n, Ms.Two.q(m))) == True{} : Bool}) ->
  {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in, Ms.St(o, gs, p, m, gr)), 1, U.U(Ms.Two.q(m)), U.U(Nat.add(n, Ms.Two.q(m))), None{}, Ms.Two.f(m), st) == Far(in, Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}:
  match in gr o:
    case True{} Nil{} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(Ms.Two.q(m)), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, Nil{}, bits}},
        Ex.Wasm.w64(U.U(Nat.add(n, Ms.Two.q(m)))), N.from(Nu.n64(), Nat.add(n, Ms.Two.q(m))), wide(Nat.add(n, Ms.Two.q(m)), hn({==})))
    case True{} Con{True{}, +rest} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{Ms.Num(Ms.Two.q(m)), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, List.drop(&2, Bool, Con{True{}, rest}, 1n), bits}},
        Ex.Wasm.w64(U.U(Nat.add(n, Ms.Two.q(m)))), N.from(Nu.n64(), Nat.add(n, Ms.Two.q(m))), wide(Nat.add(n, Ms.Two.q(m)), hn({==})))
    case True{} Con{False{}, +rest} Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, List.drop(&2, Bool, Con{False{}, rest}, 1n), bits}},
        Ex.Wasm.w64(U.U(Ms.Two.q(m))), N.from(Nu.n64(), Ms.Two.q(m)), wide(Ms.Two.q(m), hp))
    case False{} +gr0 Ms.Out{+ts, +es, +ds, +xs, +bits}:
      Equal.cong(Word(Nu.n64()), Ex.Wasm.Plain, w => Ex.Wasm.Plain.ok{Con{S.I(4294967295), st}, Ex.Wasm.Store{ts, [A.Pages(p, Ms.Two.b(m)), Mm.Wasm.Mem{False{}, w, None{}, Ms.Two.f(m)}], gs, es, ds, xs, gr0, bits}},
        Ex.Wasm.w64(U.U(Ms.Two.q(m))), N.from(Nu.n64(), Ms.Two.q(m)), wide(Ms.Two.q(m), hp))

def far.begin(+lim: Word(Nu.n64()), o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, +m: Ms.Two, -gr: List<&2, Bool>, -n: Nat, -st: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.exec.memory_grow(lim, 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)) ==
    Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(Nu.n64(), Ms.Two.q(m))), Ex.Wasm.limit32(lim, None{}), None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) : Ex.Wasm.Plain}:
  match o:
    case Ms.Out{_, _, _, _, _}:
      {==}

def exec.far(+lim: Word(Nu.n64()), +o: Ms.Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Ms.Two, +gr: List<&2, Bool>, +n: Nat, -st: List<&2, Sx.Wasm.Value>, +hp: A.Few(Ms.Two.q(m)), +hn: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {Ex.Wasm.exec.memory_grow(lim, 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(lim)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}:
  +f = A.pages.fit(Ms.Two.q(m), hp)
  +l = Ex.Wasm.limit32(lim, None{})
  Equal.trans(Ex.Wasm.Plain, Ex.Wasm.exec.memory_grow(lim, 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
    Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(Nu.n64(), Ms.Two.q(m))), l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)),
    Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
    far.begin(lim, o, gs, p, m, gr, n, st),
    (%Equal.sym(U32, Ex.Wasm.u32(N.from(Nu.n64(), Ms.Two.q(m))), U.U(Ms.Two.q(m)), low(Ms.Two.q(m))) : {Ex.Wasm.grow32(1, _, l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     %Equal.sym(U32, U32.add(U.U(Ms.Two.q(m)), U.U(n)), U.U(Nat.add(n, Ms.Two.q(m))), Equal.trans(U32, U32.add(U.U(Ms.Two.q(m)), U.U(n)), U32.add(U.U(n), U.U(Ms.Two.q(m))), U.U(Nat.add(n, Ms.Two.q(m))), U32.add_comm(U.U(Ms.Two.q(m)), U.U(n)), U.add(n, Ms.Two.q(m)))) :
       {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(Bool.and(U32.is_ge(_, U.U(Ms.Two.q(m))), U32.is_le(_, l)), Ms.St(o, gs, p, m, gr)), 1, U.U(Ms.Two.q(m)), _, None{}, Ms.Two.f(m), st) ==
         Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     %Equal.sym(Bool, Bool.and(U32.is_ge(U.U(Nat.add(n, Ms.Two.q(m))), U.U(Ms.Two.q(m))), U32.is_le(U.U(Nat.add(n, Ms.Two.q(m))), l)), Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), in(n, Ms.Two.q(m), l, hn, f)) :
       {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, Ms.St(o, gs, p, m, gr)), 1, U.U(Ms.Two.q(m)), U.U(Nat.add(n, Ms.Two.q(m))), None{}, Ms.Two.f(m), st) ==
         Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain};
     far.of(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), gr, st, o, gs, n, p, m, f, e => N.fits.le(Nu.n32(), Nat.add(n, Ms.Two.q(m)), U32.to_nat(l), e, Dou.fits.u32(l)))
     : {Ex.Wasm.grow32(1, Ex.Wasm.u32(N.from(Nu.n64(), Ms.Two.q(m))), l, None{}, Ms.Two.f(m), U.U(n), st, Ms.St(o, gs, p, m, gr)) == Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), U32.to_nat(l)), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr) : Ex.Wasm.Plain}))

def far_grow(+fx: Ex.Wasm.Fixed, e: S.Env, +o: Ms.Out, +gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Ms.Two, +gr: List<&2, Bool>, +n: Nat,
  -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(Ms.Two.q(m)), +hn: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.memory_grow{1}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))) ==
    Grown.at(e, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.trans(R.Cfg, R.Cfg.step(fx, S.At(S.Env{labels, results, callers, cs}, Con{Sx.Wasm.Instr.memory_grow{1}, k}, Con{Ms.Num(n), st}, ls, Ms.St(o, gs, p, m, gr))),
        R.Cfg.stepped(Ex.Wasm.step.plain(Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr), k, labels, results, ls), callers, cs),
        Grown.at(S.Env{labels, results, callers, cs}, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)),
        Equal.cong(Ex.Wasm.Plain, R.Cfg, r => R.Cfg.stepped(Ex.Wasm.step.plain(r, k, labels, results, ls), callers, cs),
          Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Ms.Num(n), st}, Ms.St(o, gs, p, m, gr)),
          Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr),
          exec.far(Ex.Wasm.Fixed.pages(fx), o, gs, p, m, gr, n, st, hp, hn)),
        grown.step(labels, results, callers, cs, k, ls, Far(Nat.is_le(Nat.add(n, Ms.Two.q(m)), Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(gr), st, o, gs, n, p, m, gr)))
