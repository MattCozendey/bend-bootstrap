# Compiler/Cir: layer A of the proofs of the laws (Compiler/proof.bend)
# =====================================================================
#
#   A (translation): the module that Cir.module makes of the machine runs in
#     the Bend version of WASM as Cir.exec says (Cir.result), for any image of
#     fewer than 2^26 cells, when Cir.exec never traps, on an engine that
#     grants each grow within its pages; on any other engine, it gives the
#     same or runs out of memory, in one fuel for all of the engine's answers;
#     it is in the subset; and a module whose program halts at once gives no
#     result, and is in the subset.

import Base
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../impl.bend as C
import ../need_big.bend as N
import ../img_small.bend as G
import ./halt.bend as PH
import ./more_fuel.bend as MF
import ./module_round_trip.bend as M
import ./module_valid.bend as V
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_code_size.bend as CS
import ./simulation_host.bend as H

# the module that Compiler.module.of makes of prog is Cir.module's, encoded
def module.of(prog: Cr.Cir.Stmt, regs: Nat, cells: List<&2, Cr.Cir.Cell>) ->
  {Cr.Wasm.encode(Cr.Cir.module(prog, regs, cells)) == C.Compiler.module.of(prog, regs, cells) : List<&2, Word(8n)>}:
  {==}

# the machine's module, on an engine with the answers gs, gives Cir's outcome x (a result, out of memory or no
# result) or runs out of memory after a refusal
def mach_wasm.host(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, hx: H.is.ro(x),
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs})):
  %module.of(Mc.Mach.code(), Mc.Mach.regs(), cells) : &f:Nat -> H.HO(x, gs, Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}))
  H.mach.all(n, cells, i, m, x, gs, small, hx, e)

# a host outcome of x, at one fuel, and a result, at another: x is that result
def sound.ho(+x: Wa.Wasm.Outcome, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  nx: {MF.done(x) == True{} : Bool},
  q: &f2:Nat -> H.HO(x, gs, Wa.Wasm.run(f2, w, i, eng)),
  e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f2, p) = q
  match p:
    case Inl{eq}:
      +r2 = MF.run.more(f, f2, w, i, eng, Wa.Wasm.Outcome.result{o}, {==}, e)
      +cm = Equal.cong(Nat, Wa.Wasm.Outcome, z => Wa.Wasm.run(z, w, i, eng), Nat.add(f2, f), Nat.add(f, f2), Z.add.comm(f2, f))
      Equal.trans(Wa.Wasm.Outcome, x, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.Outcome.result{o},
        Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), x, MF.run.more(f2, f, w, i, eng, x, nx, eq)),
        Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.run(Nat.add(f, f2), w, i, eng), Wa.Wasm.Outcome.result{o}, cm, r2))
    case Inr{r}:
      (+k, r1) = r
      (hg, eo) = r1
      +r2 = MF.run.more(f, f2, w, i, eng, Wa.Wasm.Outcome.result{o}, {==}, e)
      +cm = Equal.cong(Nat, Wa.Wasm.Outcome, z => Wa.Wasm.run(z, w, i, eng), Nat.add(f2, f), Nat.add(f, f2), Z.add.comm(f2, f))
      Empty.absurd({x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        H.res.is(Wa.Wasm.Outcome.out_of_memory{}, o,
          Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.out_of_memory{}, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.Outcome.result{o},
            Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.Outcome.out_of_memory{}, MF.run.more(f2, f, w, i, eng, Wa.Wasm.Outcome.out_of_memory{}, {==}, eo)),
            Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.run(Nat.add(f, f2), w, i, eng), Wa.Wasm.Outcome.result{o}, cm, r2))))

# Cir's outcome x, which is a result, out of memory or no result, is the result that the machine's module gives at the
# fuel f (e)
def sound.ro(+x: Wa.Wasm.Outcome, +f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, hx: H.is.ro(x), nx: {MF.done(x) == True{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  +ex: {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  Equal.trans(Wa.Wasm.Outcome, Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m), x, Wa.Wasm.Outcome.result{o}, ex,
    sound.ho(x, f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, gs, o, nx,
      mach_wasm.host(Nat.add(41n, f), cells, i, m, x, gs, small, hx, ex), e))

# a result at the fuel f is the result at the fuel 41 + f
def sound.more(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.run(Nat.add(f, 41n), w, i, eng), Wa.Wasm.Outcome.result{o},
    Equal.cong(Nat, Wa.Wasm.Outcome, z => Wa.Wasm.run(z, w, i, eng), Nat.add(41n, f), Nat.add(f, 41n), Z.add.comm(41n, f)),
    MF.run.more(f, 41n, w, i, eng, Wa.Wasm.Outcome.result{o}, {==}, e))

# the host's run at the fuel 41 + f is out of fuel, or out of memory (q), so that it is not the result that it gives at
# the fuel f (e)
def sound.nd.of(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  q: Or({Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
  e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> Empty:
  match q:
    case Inl{eq}:
      H.ndo.is(Wa.Wasm.Outcome.result{o}, Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.not_done{},
        Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.result{o}, sound.more(f, w, i, eng, o, e)), eq))
    case Inr{eq}:
      H.res.is(Wa.Wasm.Outcome.out_of_memory{}, o, Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.out_of_memory{}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.result{o},
        Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.out_of_memory{}, eq), sound.more(f, w, i, eng, o, e)))

# Cir's outcome at the fuel 41 + f is not out of fuel: the machine's module, in that fuel, would be out of fuel, or
# out of memory, and it gives a result at the fuel f
def sound.nd(+f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  ex: {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) -> Empty:
  sound.nd.of(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, o,
    H.ho.or(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}),
      (%module.of(Mc.Mach.code(), Mc.Mach.regs(), cells) : H.HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), _, i, Wa.Wasm.Engine{m, gs}));
        H.mach.all.nd(Nat.add(41n, f), Nat.add(41n, f), cells, i, m, gs, small, N.le_add_r(41n, f), N.le_refl(Nat.add(41n, f)), ex))), e)

# Cir's outcome at the fuel 41 + f is a result, out of memory or no result (the machine's module gives it at the fuel
# f), a trap (safe), or out of fuel (sound.nd); it is never unsupported
def sound.of(x: Wa.Wasm.Outcome, +f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @n:Nat -> {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  ex: {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match x:
    case Wa.Wasm.Outcome.result{+o2}:
      sound.ro(Wa.Wasm.Outcome.result{o2}, f, cells, i, m, gs, o, small, Unit{}, {==}, e, ex)
    case Wa.Wasm.Outcome.out_of_memory{}:
      sound.ro(Wa.Wasm.Outcome.out_of_memory{}, f, cells, i, m, gs, o, small, Unit{}, {==}, e, ex)
    case Wa.Wasm.Outcome.no_result{}:
      sound.ro(Wa.Wasm.Outcome.no_result{}, f, cells, i, m, gs, o, small, Unit{}, {==}, e, ex)
    case Wa.Wasm.Outcome.unsupported{}:
      Empty.absurd({Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        (%ex : H.is.cir(_); H.result.cir(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m)))
    case Wa.Wasm.Outcome.trap{}:
      Empty.absurd({Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        safe(Nat.add(41n, f), ex))
    case Wa.Wasm.Outcome.not_done{}:
      Empty.absurd({Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        sound.nd(f, cells, i, m, gs, o, small, e, ex))

# A: a result of the machine's module, on any engine, is one that Cir gives
# with the engine's pages: a grow that the engine refuses makes the module
# run out of memory, so it gives no result
def mach_wasm.sound(
  +f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @n:Nat -> {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (Nat.add(41n, f), sound.of(Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m), f, cells, i, m, gs, o, small, safe, e, {==}))

# an outcome that is not unsupported (ux) is not equal to unsupported
def nu.use(-x: Wa.Wasm.Outcome, ux: H.is.cir(x), e: {x == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  %e : H.is.cir(_)
  ux

# a run that is x at the fuel f2 (eq), where x is done and not unsupported,
# is not unsupported at the fuel f (e): each holds at the fuel f + f2
def su.at(+x: Wa.Wasm.Outcome, +f: Nat, +f2: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine,
  nx: {MF.done(x) == True{} : Bool}, ux: H.is.cir(x),
  eq: {Wa.Wasm.run(f2, w, i, eng) == x : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  +u1 = MF.run.more(f, f2, w, i, eng, Wa.Wasm.Outcome.unsupported{}, {==}, e)
  +cm = Equal.cong(Nat, Wa.Wasm.Outcome, z => Wa.Wasm.run(z, w, i, eng), Nat.add(f2, f), Nat.add(f, f2), Z.add.comm(f2, f))
  +u2 = Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.run(Nat.add(f, f2), w, i, eng), Wa.Wasm.Outcome.unsupported{}, cm, u1)
  nu.use(x, ux, Equal.trans(Wa.Wasm.Outcome, x, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), Wa.Wasm.Outcome.unsupported{},
    Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f2, f), w, i, eng), x, MF.run.more(f2, f, w, i, eng, x, nx, eq)), u2))

# at some fuel (q), the run is x, done and not unsupported, or out of memory:
# so it is not unsupported at the fuel f (e)
def su.ho(+x: Wa.Wasm.Outcome, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +gs: List<&2, Bool>,
  nx: {MF.done(x) == True{} : Bool}, ux: H.is.cir(x),
  q: &f2:Nat -> H.HO(x, gs, Wa.Wasm.run(f2, w, i, eng)),
  e: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  (+f2, p) = q
  match p:
    case Inl{eq}:
      su.at(x, f, f2, w, i, eng, nx, ux, eq, e)
    case Inr{r}:
      (+k, r1) = r
      (hg, eo) = r1
      su.at(Wa.Wasm.Outcome.out_of_memory{}, f, f2, w, i, eng, {==}, Unit{}, eo, e)

# a run y that is unsupported (u) is not out of fuel, nor out of memory (q)
def su.or(-y: Wa.Wasm.Outcome, u: {y == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  q: Or({y == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}, {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) -> Empty:
  match q:
    case Inl{eq}:
      nu.use(Wa.Wasm.Outcome.not_done{}, Unit{}, Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.not_done{}, y, Wa.Wasm.Outcome.unsupported{}, Equal.sym(Wa.Wasm.Outcome, y, Wa.Wasm.Outcome.not_done{}, eq), u))
    case Inr{eq}:
      nu.use(Wa.Wasm.Outcome.out_of_memory{}, Unit{}, Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.out_of_memory{}, y, Wa.Wasm.Outcome.unsupported{}, Equal.sym(Wa.Wasm.Outcome, y, Wa.Wasm.Outcome.out_of_memory{}, eq), u))

# Cir's outcome at the fuel 41 + f is out of fuel (ex): the machine's module,
# in that fuel, is out of fuel or out of memory, so it is not unsupported at
# the fuel f (e)
def su.nd(+f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  ex: {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  +u1 = MF.run.more(f, 41n, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, Wa.Wasm.Outcome.unsupported{}, {==}, e)
  +u2 = Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), Wa.Wasm.run(Nat.add(f, 41n), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), Wa.Wasm.Outcome.unsupported{},
    Equal.cong(Nat, Wa.Wasm.Outcome, z => Wa.Wasm.run(z, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), Nat.add(41n, f), Nat.add(f, 41n), Z.add.comm(41n, f)), u1)
  su.or(Wa.Wasm.run(Nat.add(41n, f), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), u2,
    H.ho.or(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}),
      (%module.of(Mc.Mach.code(), Mc.Mach.regs(), cells) : H.HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), _, i, Wa.Wasm.Engine{m, gs}));
        H.mach.all.nd(Nat.add(41n, f), Nat.add(41n, f), cells, i, m, gs, small, N.le_add_r(41n, f), N.le_refl(Nat.add(41n, f)), ex))))

# Cir's outcome x at the fuel 41 + f is a result, out of memory or no result
# (the machine's module gives it, or runs out of memory), a trap (safe), or
# out of fuel (su.nd); it is never unsupported: so neither is the module's
# run at the fuel f (e)
def su.of(x: Wa.Wasm.Outcome, +f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @n:Nat -> {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  ex: {Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) -> Empty:
  match x:
    case Wa.Wasm.Outcome.result{+o2}:
      su.ho(Wa.Wasm.Outcome.result{o2}, f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, gs, {==}, Unit{},
        mach_wasm.host(Nat.add(41n, f), cells, i, m, Wa.Wasm.Outcome.result{o2}, gs, small, Unit{}, ex), e)
    case Wa.Wasm.Outcome.out_of_memory{}:
      su.ho(Wa.Wasm.Outcome.out_of_memory{}, f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, gs, {==}, Unit{},
        mach_wasm.host(Nat.add(41n, f), cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, gs, small, Unit{}, ex), e)
    case Wa.Wasm.Outcome.no_result{}:
      su.ho(Wa.Wasm.Outcome.no_result{}, f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}, gs, {==}, Unit{},
        mach_wasm.host(Nat.add(41n, f), cells, i, m, Wa.Wasm.Outcome.no_result{}, gs, small, Unit{}, ex), e)
    case Wa.Wasm.Outcome.unsupported{}:
      (%ex : H.is.cir(_); H.result.cir(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m))
    case Wa.Wasm.Outcome.trap{}:
      safe(Nat.add(41n, f), ex)
    case Wa.Wasm.Outcome.not_done{}:
      su.nd(f, cells, i, m, gs, small, ex, e)

# A: the machine's module is in the subset, on any engine, when Cir.exec
# never traps
def mach_wasm.in_subset(
  +f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @n:Nat -> {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}
) -> Empty:
  su.of(Cr.Cir.result(Nat.add(41n, f), Mc.Mach.code(), Mc.Mach.regs(), cells, i, m), f, cells, i, m, gs, small, safe, e, {==})

# Uniform fuel across grow answers (mach_wasm.uniform)
# ----------------------------------------------------

def u.EXM(-B: Wa.Wasm.Memory -> Data) -> Data:
  Sigma<&2, &2, Wa.Wasm.Memory, m => B(m)>

def u.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def u.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, N.false_ne_true(h))

def u.nat.eq(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, N.false_ne_true(h))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, N.false_ne_true(h))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, u.nat.eq(p, q, h))

def u.len.set(xs: List<&2, U32>, i: Nat, v: U32) ->
  {List.length(&2, U32, List.set(&2, U32, xs, i, v)) == List.length(&2, U32, xs) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +t} 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, t, q, v)), List.length(&2, U32, t), u.len.set(t, q, v))

def u.get.set2(xs: List<&2, U32>, +v: U32, h: {Nat.is_lt(2n, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, xs, 2n, v), 2n) == Some{v} : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      Empty.absurd({List.get(&2, U32, Nil{}, 2n) == Some{v} : Maybe<&2, U32>}, N.false_ne_true(h))
    case Con{_, Nil{}}:
      Empty.absurd({List.get(&2, U32, List.set(&2, U32, xs, 2n, v), 2n) == Some{v} : Maybe<&2, U32>}, N.false_ne_true(h))
    case Con{_, Con{_, Nil{}}}:
      Empty.absurd({List.get(&2, U32, List.set(&2, U32, xs, 2n, v), 2n) == Some{v} : Maybe<&2, U32>}, N.false_ne_true(h))
    case Con{_, Con{_, Con{_, _}}}:
      {==}

def u.get.set.ne2(xs: List<&2, U32>, i: Nat, +w: U32, +v: U32,
  hne: {Nat.is_eq(i, 2n) == False{} : Bool}, h: {List.get(&2, U32, xs, 2n) == Some{v} : Maybe<&2, U32>}) ->
  {List.get(&2, U32, List.set(&2, U32, xs, i, w), 2n) == Some{v} : Maybe<&2, U32>}:
  match xs i:
    case Nil{} _:
      h
    case Con{_, _} 0n:
      h
    case Con{_, Nil{}} 1n+_:
      h
    case Con{_, Con{_, _}} 1n:
      h
    case Con{_, Con{_, Nil{}}} 2n+_:
      h
    case Con{_, Con{_, Con{_, _}}} 2n:
      Empty.absurd({List.get(&2, U32, List.set(&2, U32, xs, 2n, w), 2n) == Some{v} : Maybe<&2, U32>}, N.true_ne_false(hne))
    case Con{_, Con{_, Con{_, _}}} 3n+_:
      h

def u.call.is.done(c: Wa.Wasm.Call) -> Data:
  match c:
    case Wa.Wasm.Call.done{_, _, _}:
      Unit
    case _:
      Empty

def u.call.done.inj(c: Wa.Wasm.Call, -rs: List<&2, U32>, -m: Wa.Wasm.Memory, -n: Nat,
  e: {c == Wa.Wasm.Call.done{rs, m, n} : Wa.Wasm.Call}) -> u.call.is.done(c):
  %Equal.sym(Wa.Wasm.Call, c, Wa.Wasm.Call.done{rs, m, n}, e) : u.call.is.done(_)
  Unit{}

def u.done.rs(c: Wa.Wasm.Call) -> List<&2, U32>:
  match c:
    case Wa.Wasm.Call.done{rs, _, _}:
      rs
    case _:
      []

def u.done.mem(c: Wa.Wasm.Call) -> Wa.Wasm.Memory:
  match c:
    case Wa.Wasm.Call.done{_, m, _}:
      m
    case _:
      Wa.Wasm.Memory{0, 0, [], Wa.Wasm.Bytes.zero{}}

def u.done.steps(c: Wa.Wasm.Call) -> Nat:
  match c:
    case Wa.Wasm.Call.done{_, _, n}:
      n
    case _:
      0n

def u.call.plus.inv(c: Wa.Wasm.Call, +rs: List<&2, U32>, +m: Wa.Wasm.Memory, +n: Nat,
  +e: {Wa.Wasm.call.plus(c) == Wa.Wasm.Call.done{rs, m, n} : Wa.Wasm.Call}) ->
  S.EX(k => S.P2({c == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})):
  match c:
    case Wa.Wasm.Call.done{+rs1, +m1, +k}:
      +ers = Equal.cong(Wa.Wasm.Call, List<&2, U32>, z => u.done.rs(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +en = Equal.cong(Wa.Wasm.Call, Nat, z => u.done.steps(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      (k, ((%ers : {Wa.Wasm.Call.done{rs1, m1, k} == Wa.Wasm.Call.done{_, m, k} : Wa.Wasm.Call};
            %em : {Wa.Wasm.Call.done{rs1, m1, k} == Wa.Wasm.Call.done{rs1, _, k} : Wa.Wasm.Call}; {==}), en))
    case Wa.Wasm.Call.trap{+m1}:
      Empty.absurd(S.EX(k => S.P2({Wa.Wasm.Call.trap{m1} == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})),
        u.call.done.inj(Wa.Wasm.Call.trap{m1}, rs, m, n, e))
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd(S.EX(k => S.P2({Wa.Wasm.Call.not_done{} == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, m, n, e))

# One step of Wasm.step on [] vs gs: synchronized (consuming k0 grows), or a refused memory.grow
def u.mem.p(m: Wa.Wasm.Memory) -> U32:
  match m:
    case Wa.Wasm.Memory{p, _, _, _}:
      p

def u.mem.lim(m: Wa.Wasm.Memory) -> U32:
  match m:
    case Wa.Wasm.Memory{_, lim, _, _}:
      lim

def u.mem.B(m: Wa.Wasm.Memory) -> Wa.Wasm.Bytes:
  match m:
    case Wa.Wasm.Memory{_, _, _, B}:
      B

def u.SyncOf(s0: Wa.Wasm.Step, +s1: Wa.Wasm.Step, +gs: List<&2, Bool>) -> Data:
  match s0:
    case Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, _, B2}}:
      {s1 == Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step}
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, _, B2}}:
      {s1 == Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step}
    case Wa.Wasm.Step.next{fr2, Wa.Wasm.Memory{p2, lim2, gs0, B2}}:
      S.P2({gs0 == [] : List<&2, Bool>},
        {s1 == Wa.Wasm.Step.next{fr2, Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step})

def u.Refused(+fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +s1: Wa.Wasm.Step) -> Data:
  Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, rest =>
  Sigma<&2, &2, List<&2, Wa.Wasm.Label>, labels =>
  Sigma<&2, &2, Nat, results =>
  Sigma<&2, &2, U32, d =>
  Sigma<&2, &2, List<&2, U32>, s =>
  Sigma<&2, &2, List<&2, U32>, locals =>
    S.P2({fr == Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals} : Wa.Wasm.Frame},
    S.P2({Wa.Wasm.grants(gs) == False{} : Bool},
      {s1 == Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals},
        Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}))>>>>>>

# One step of Wasm.step on [] vs gs: synchronized (consuming k0 grows), or a refused memory.grow
def u.StepSync(+fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> Data:
  +s0 = Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B})
  +s1 = Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B})
  S.OR(S.EX(k0 => u.SyncOf(s0, s1, S.Drop(k0, gs))), u.Refused(fr, p, lim, gs, B, s1))

def u.step.sync.br(ls: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.br(ls, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.br(ls, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ls:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Label{n, loop, after, h}, outer}:
      match loop:
        case None{}:
          ({==}, {==})
        case Some{body}:
          ({==}, {==})

def u.step.sync.br_if.if(zero: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match zero:
    case True{}:
      ({==}, {==})
    case False{}:
      u.step.sync.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, p, lim, gs, B)

def u.step.sync.peeked(pk: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>) ->
  u.SyncOf(Wa.Wasm.step.peeked(pk, p, lim, [], rest, labels, results, s, locals),
    Wa.Wasm.step.peeked(pk, p, lim, gs, rest, labels, results, s, locals), gs):
  match pk:
    case Wa.Wasm.Peek{_, _}:
      ({==}, {==})

def u.step.sync.loaded(ok: Bool, wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ok:
    case False{}:
      {==}
    case True{}:
      u.step.sync.peeked(Wa.Wasm.load.of(wide, B, ea), p, lim, gs, rest, labels, results, s, locals)

def u.step.sync.stored(ok: Bool, wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ok:
    case False{}:
      {==}
    case True{}:
      ({==}, {==})

def u.step.sync.block(t: Maybe<&2, Wa.Wasm.Type>, loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match t:
    case None{}:
      {==}
    case Some{Wa.Wasm.Type{_, _}}:
      ({==}, {==})

def u.step.sync.within.go(in: Bool, gr: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>, +locals: List<&2, U32>,
  +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  S.OR(
    S.EX(k0 => u.SyncOf(
      Wa.Wasm.step.within(in, p, n, lim, [], B, rest, labels, results, s, locals),
      Wa.Wasm.step.within(in, p, n, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
    u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
      Wa.Wasm.step.within(in, p, n, lim, gs, B, rest, labels, results, s, locals))):
  match in gr:
    case False{} _:
      Inl{(0n, ({==}, {==}))}
    case True{} True{}:
      Inl{(1n, ({==}, (%Equal.sym(Bool, Wa.Wasm.grants(gs), True{}, egr) :
        {Wa.Wasm.step.grown(_, p, n, lim, List.drop(&2, Bool, gs, 1n), B, rest, labels, results, s, locals) ==
          Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, Wa.Wasm.Memory{n, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}; {==})))}
    case True{} False{}:
      Inr{(rest, (labels, (results, (d, (s, (locals, ({==}, (egr,
        (%Equal.sym(Bool, Wa.Wasm.grants(gs), False{}, egr) :
          {Wa.Wasm.step.grown(_, p, n, lim, List.drop(&2, Bool, gs, 1n), B, rest, labels, results, s, locals) ==
            Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}; {==})))))))))}

def u.step.sync.within(+in: Bool, +gr: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>, +locals: List<&2, U32>,
  +ein: {Bool.and(U32.is_ge(n, p), U32.is_le(n, lim)) == in : Bool},
  +en: {U32.add(p, d) == n : U32},
  +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  u.StepSync(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B):
  %Equal.sym(U32, U32.add(p, d), n, en) :
    S.OR(
      S.EX(k0 => u.SyncOf(
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, [], B, rest, labels, results, s, locals),
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
      u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, rest, labels, results, s, locals)))
  %Equal.sym(Bool, Bool.and(U32.is_ge(n, p), U32.is_le(n, lim)), in, ein) :
    S.OR(
      S.EX(k0 => u.SyncOf(
        Wa.Wasm.step.within(_, p, n, lim, [], B, rest, labels, results, s, locals),
        Wa.Wasm.step.within(_, p, n, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
      u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
        Wa.Wasm.step.within(_, p, n, lim, gs, B, rest, labels, results, s, locals)))
  u.step.sync.within.go(in, gr, p, n, lim, gs, B, rest, labels, results, d, s, locals, egr)

def u.step.sync(fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> u.StepSync(fr, p, lim, gs, B):
  match fr:
    case Wa.Wasm.Frame{code, +labels, +results, +stack, +locals}:
      match code:
        case Nil{}:
          match labels:
            case Nil{}:
              Inl{(0n, {==})}
            case Con{Wa.Wasm.Label{_, _, _, _}, _}:
              Inl{(0n, ({==}, {==}))}
        case Con{x, +rest}:
          match x:
            case Wa.Wasm.Instr.const{_}:
              Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_get{_}:
              Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_set{_}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, _}:
                  Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_tee{_}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, _}:
                  Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.op{_}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, Nil{}}:
                  Inl{(0n, {==})}
                case Con{_, Con{_, _}}:
                  Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.eqz{}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, _}:
                  Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.load{+o}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{+a, +s}:
                  Inl{(0n, u.step.sync.loaded(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.load8_u{+o}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{+a, +s}:
                  Inl{(0n, u.step.sync.loaded(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.store{+o}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, Nil{}}:
                  Inl{(0n, {==})}
                case Con{+v, Con{+a, +s}}:
                  Inl{(0n, u.step.sync.stored(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.store8{+o}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{_, Nil{}}:
                  Inl{(0n, {==})}
                case Con{+v, Con{+a, +s}}:
                  Inl{(0n, u.step.sync.stored(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.memory_size{}:
              Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.memory_grow{}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{+d, +s}:
                  u.step.sync.within(Bool.and(U32.is_ge(U32.add(p, d), p), U32.is_le(U32.add(p, d), lim)), Wa.Wasm.grants(gs),
                    p, U32.add(p, d), lim, gs, B, rest, labels, results, d, s, locals, {==}, {==}, {==})
            case Wa.Wasm.Instr.block{+bt, +body}:
              Inl{(0n, u.step.sync.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.loop{+bt, +body}:
              Inl{(0n, u.step.sync.block(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.br{+l}:
              Inl{(0n, u.step.sync.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.br_if{+l}:
              match stack:
                case Nil{}:
                  Inl{(0n, {==})}
                case Con{+c, +s}:
                  Inl{(0n, u.step.sync.br_if.if(U32.is_zero(c), l, rest, labels, results, s, locals, p, lim, gs, B))}

# Syntactic predicates for Cir.alloc and Cir.run
# ----------------------------------------------

def u.no_grow(xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}:
          False{}
        case Wa.Wasm.Instr.block{_, body}:
          u.no_grow(body) && u.no_grow(rest)
        case Wa.Wasm.Instr.loop{_, body}:
          u.no_grow(body) && u.no_grow(rest)
        case _:
          u.no_grow(rest)

def u.op.tag(o: Wa.Wasm.Op) -> Nat:
  match o:
    case Wa.Wasm.Op.eq{}:
      0n
    case Wa.Wasm.Op.ne{}:
      1n
    case _:
      2n

def u.op.eq.ok(o: Wa.Wasm.Op, h: {Nat.is_eq(u.op.tag(o), 0n) == True{} : Bool}) -> {o == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}:
  match o:
    case Wa.Wasm.Op.eq{}:
      {==}
    case Wa.Wasm.Op.add{}:
      Empty.absurd({Wa.Wasm.Op.add{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.sub{}:
      Empty.absurd({Wa.Wasm.Op.sub{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.and{}:
      Empty.absurd({Wa.Wasm.Op.and{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.or{}:
      Empty.absurd({Wa.Wasm.Op.or{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.shl{}:
      Empty.absurd({Wa.Wasm.Op.shl{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.shr_u{}:
      Empty.absurd({Wa.Wasm.Op.shr_u{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.ne{}:
      Empty.absurd({Wa.Wasm.Op.ne{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.lt_u{}:
      Empty.absurd({Wa.Wasm.Op.lt_u{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.gt_u{}:
      Empty.absurd({Wa.Wasm.Op.gt_u{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.le_u{}:
      Empty.absurd({Wa.Wasm.Op.le_u{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.ge_u{}:
      Empty.absurd({Wa.Wasm.Op.ge_u{} == Wa.Wasm.Op.eq{} : Wa.Wasm.Op}, N.false_ne_true(h))

def u.op.ne.ok(o: Wa.Wasm.Op, h: {Nat.is_eq(u.op.tag(o), 1n) == True{} : Bool}) -> {o == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}:
  match o:
    case Wa.Wasm.Op.ne{}:
      {==}
    case Wa.Wasm.Op.add{}:
      Empty.absurd({Wa.Wasm.Op.add{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.sub{}:
      Empty.absurd({Wa.Wasm.Op.sub{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.and{}:
      Empty.absurd({Wa.Wasm.Op.and{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.or{}:
      Empty.absurd({Wa.Wasm.Op.or{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.shl{}:
      Empty.absurd({Wa.Wasm.Op.shl{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.shr_u{}:
      Empty.absurd({Wa.Wasm.Op.shr_u{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.eq{}:
      Empty.absurd({Wa.Wasm.Op.eq{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.lt_u{}:
      Empty.absurd({Wa.Wasm.Op.lt_u{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.gt_u{}:
      Empty.absurd({Wa.Wasm.Op.gt_u{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.le_u{}:
      Empty.absurd({Wa.Wasm.Op.le_u{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))
    case Wa.Wasm.Op.ge_u{}:
      Empty.absurd({Wa.Wasm.Op.ge_u{} == Wa.Wasm.Op.ne{} : Wa.Wasm.Op}, N.false_ne_true(h))

def u.is_empty_bt(bt: Wa.Wasm.Blocktype) -> Bool:
  match bt:
    case Wa.Wasm.Blocktype.empty{}:
      True{}
    case Wa.Wasm.Blocktype.i32{}:
      False{}
    case Wa.Wasm.Blocktype.index{_}:
      False{}

def u.empty_bt.eq(bt: Wa.Wasm.Blocktype, h: {u.is_empty_bt(bt) == True{} : Bool}) ->
  {bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype}:
  match bt:
    case Wa.Wasm.Blocktype.empty{}:
      {==}
    case Wa.Wasm.Blocktype.i32{}:
      Empty.absurd({Wa.Wasm.Blocktype.i32{} == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype}, N.false_ne_true(h))
    case Wa.Wasm.Blocktype.index{x}:
      Empty.absurd({Wa.Wasm.Blocktype.index{x} == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype}, N.false_ne_true(h))

def u.instr.tag(x: Wa.Wasm.Instr) -> Nat:
  match x:
    case Wa.Wasm.Instr.const{_}:
      0n
    case Wa.Wasm.Instr.local_get{_}:
      1n
    case Wa.Wasm.Instr.local_set{_}:
      2n
    case Wa.Wasm.Instr.op{_}:
      3n
    case Wa.Wasm.Instr.block{_, _}:
      4n
    case Wa.Wasm.Instr.br{_}:
      5n
    case Wa.Wasm.Instr.br_if{_}:
      6n
    case _:
      7n

def u.InstrAt(k: Nat, x: Wa.Wasm.Instr) -> Data:
  match k:
    case 0n:
      Sigma<&2, &2, U32, n => {x == Wa.Wasm.Instr.const{n} : Wa.Wasm.Instr}>
    case 1n:
      Sigma<&2, &2, U32, i => {x == Wa.Wasm.Instr.local_get{i} : Wa.Wasm.Instr}>
    case 2n:
      Sigma<&2, &2, U32, i => {x == Wa.Wasm.Instr.local_set{i} : Wa.Wasm.Instr}>
    case 3n:
      Sigma<&2, &2, Wa.Wasm.Op, o => {x == Wa.Wasm.Instr.op{o} : Wa.Wasm.Instr}>
    case 4n:
      Sigma<&2, &2, Wa.Wasm.Blocktype, bt => Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, body => {x == Wa.Wasm.Instr.block{bt, body} : Wa.Wasm.Instr}>>
    case 5n:
      Sigma<&2, &2, U32, l => {x == Wa.Wasm.Instr.br{l} : Wa.Wasm.Instr}>
    case 6n:
      Sigma<&2, &2, U32, l => {x == Wa.Wasm.Instr.br_if{l} : Wa.Wasm.Instr}>
    case _:
      Unit

def u.tag7.abs(k: Nat, -x: Wa.Wasm.Instr, h: {Nat.is_eq(7n, k) == True{} : Bool}) -> u.InstrAt(k, x):
  match k:
    case 0n:
      Empty.absurd(u.InstrAt(0n, x), N.false_ne_true(h))
    case 1n:
      Empty.absurd(u.InstrAt(1n, x), N.false_ne_true(h))
    case 2n:
      Empty.absurd(u.InstrAt(2n, x), N.false_ne_true(h))
    case 3n:
      Empty.absurd(u.InstrAt(3n, x), N.false_ne_true(h))
    case 4n:
      Empty.absurd(u.InstrAt(4n, x), N.false_ne_true(h))
    case 5n:
      Empty.absurd(u.InstrAt(5n, x), N.false_ne_true(h))
    case 6n:
      Empty.absurd(u.InstrAt(6n, x), N.false_ne_true(h))
    case 7n+_:
      Unit{}

def u.instr.elim(x: Wa.Wasm.Instr, k: Nat, h: {Nat.is_eq(u.instr.tag(x), k) == True{} : Bool}) -> u.InstrAt(k, x):
  match x k:
    case Wa.Wasm.Instr.const{n} 0n:
      (n, {==})
    case Wa.Wasm.Instr.const{n} 1n+p:
      Empty.absurd(u.InstrAt(1n+p, Wa.Wasm.Instr.const{n}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_get{i} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.local_get{i}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_get{i} 1n:
      (i, {==})
    case Wa.Wasm.Instr.local_get{i} 2n+p:
      Empty.absurd(u.InstrAt(2n+p, Wa.Wasm.Instr.local_get{i}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_set{i} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.local_set{i}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_set{i} 1n:
      Empty.absurd(u.InstrAt(1n, Wa.Wasm.Instr.local_set{i}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_set{i} 2n:
      (i, {==})
    case Wa.Wasm.Instr.local_set{i} 3n+p:
      Empty.absurd(u.InstrAt(3n+p, Wa.Wasm.Instr.local_set{i}), N.false_ne_true(h))
    case Wa.Wasm.Instr.op{o} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.op{o}), N.false_ne_true(h))
    case Wa.Wasm.Instr.op{o} 1n:
      Empty.absurd(u.InstrAt(1n, Wa.Wasm.Instr.op{o}), N.false_ne_true(h))
    case Wa.Wasm.Instr.op{o} 2n:
      Empty.absurd(u.InstrAt(2n, Wa.Wasm.Instr.op{o}), N.false_ne_true(h))
    case Wa.Wasm.Instr.op{o} 3n:
      (o, {==})
    case Wa.Wasm.Instr.op{o} 4n+p:
      Empty.absurd(u.InstrAt(4n+p, Wa.Wasm.Instr.op{o}), N.false_ne_true(h))
    case Wa.Wasm.Instr.block{bt, body} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.block{bt, body}), N.false_ne_true(h))
    case Wa.Wasm.Instr.block{bt, body} 1n:
      Empty.absurd(u.InstrAt(1n, Wa.Wasm.Instr.block{bt, body}), N.false_ne_true(h))
    case Wa.Wasm.Instr.block{bt, body} 2n:
      Empty.absurd(u.InstrAt(2n, Wa.Wasm.Instr.block{bt, body}), N.false_ne_true(h))
    case Wa.Wasm.Instr.block{bt, body} 3n:
      Empty.absurd(u.InstrAt(3n, Wa.Wasm.Instr.block{bt, body}), N.false_ne_true(h))
    case Wa.Wasm.Instr.block{bt, body} 4n:
      (bt, (body, {==}))
    case Wa.Wasm.Instr.block{bt, body} 5n+p:
      Empty.absurd(u.InstrAt(5n+p, Wa.Wasm.Instr.block{bt, body}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 1n:
      Empty.absurd(u.InstrAt(1n, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 2n:
      Empty.absurd(u.InstrAt(2n, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 3n:
      Empty.absurd(u.InstrAt(3n, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 4n:
      Empty.absurd(u.InstrAt(4n, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br{l} 5n:
      (l, {==})
    case Wa.Wasm.Instr.br{l} 6n+p:
      Empty.absurd(u.InstrAt(6n+p, Wa.Wasm.Instr.br{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 0n:
      Empty.absurd(u.InstrAt(0n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 1n:
      Empty.absurd(u.InstrAt(1n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 2n:
      Empty.absurd(u.InstrAt(2n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 3n:
      Empty.absurd(u.InstrAt(3n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 4n:
      Empty.absurd(u.InstrAt(4n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 5n:
      Empty.absurd(u.InstrAt(5n, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.br_if{l} 6n:
      (l, {==})
    case Wa.Wasm.Instr.br_if{l} 7n+p:
      Empty.absurd(u.InstrAt(7n+p, Wa.Wasm.Instr.br_if{l}), N.false_ne_true(h))
    case Wa.Wasm.Instr.local_tee{i} _:
      u.tag7.abs(k, Wa.Wasm.Instr.local_tee{i}, h)
    case Wa.Wasm.Instr.eqz{} _:
      u.tag7.abs(k, Wa.Wasm.Instr.eqz{}, h)
    case Wa.Wasm.Instr.load{o} _:
      u.tag7.abs(k, Wa.Wasm.Instr.load{o}, h)
    case Wa.Wasm.Instr.load8_u{o} _:
      u.tag7.abs(k, Wa.Wasm.Instr.load8_u{o}, h)
    case Wa.Wasm.Instr.store{o} _:
      u.tag7.abs(k, Wa.Wasm.Instr.store{o}, h)
    case Wa.Wasm.Instr.store8{o} _:
      u.tag7.abs(k, Wa.Wasm.Instr.store8{o}, h)
    case Wa.Wasm.Instr.memory_size{} _:
      u.tag7.abs(k, Wa.Wasm.Instr.memory_size{}, h)
    case Wa.Wasm.Instr.memory_grow{} _:
      u.tag7.abs(k, Wa.Wasm.Instr.memory_grow{}, h)
    case Wa.Wasm.Instr.loop{bt, body} _:
      u.tag7.abs(k, Wa.Wasm.Instr.loop{bt, body}, h)

def u.instr.u32(x: Wa.Wasm.Instr) -> U32:
  match x:
    case Wa.Wasm.Instr.const{n}:
      n
    case Wa.Wasm.Instr.local_get{i}:
      i
    case Wa.Wasm.Instr.local_set{i}:
      i
    case Wa.Wasm.Instr.br{l}:
      l
    case Wa.Wasm.Instr.br_if{l}:
      l
    case _:
      0

def u.instr.op_of(x: Wa.Wasm.Instr) -> Wa.Wasm.Op:
  match x:
    case Wa.Wasm.Instr.op{o}:
      o
    case _:
      Wa.Wasm.Op.add{}

def u.instr.bt_of(x: Wa.Wasm.Instr) -> Wa.Wasm.Blocktype:
  match x:
    case Wa.Wasm.Instr.block{bt, _}:
      bt
    case _:
      Wa.Wasm.Blocktype.i32{}

def u.instr.body_of(x: Wa.Wasm.Instr) -> List<&2, Wa.Wasm.Instr>:
  match x:
    case Wa.Wasm.Instr.block{_, body}:
      body
    case _:
      Nil{}

def u.EXU(-B: U32 -> Data) -> Data:
  Sigma<&2, &2, U32, n => B(n)>

def u.chk_const(+c: U32, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 0n) && U32.is_eq(u.instr.u32(x), c)

def u.chk_const.go(+c: U32, +x: Wa.Wasm.Instr, +h2: {U32.is_eq(u.instr.u32(x), c) == True{} : Bool},
  el: u.InstrAt(0n, x)) -> {x == Wa.Wasm.Instr.const{c} : Wa.Wasm.Instr}:
  (+n, +ex) = el
  +hn = {(%ex : {U32.is_eq(u.instr.u32(_), c) == True{} : Bool}; h2) : {U32.is_eq(n, c) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.const{n}, Wa.Wasm.Instr.const{c}, ex,
    Equal.cong(U32, Wa.Wasm.Instr, z => Wa.Wasm.Instr.const{z}, n, c, Y.U32.eq(n, c, hn)))

def u.chk_const.ok(+c: U32, +x: Wa.Wasm.Instr, +h: {u.chk_const(c, x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.const{c} : Wa.Wasm.Instr}:
  u.chk_const.go(c, x, u.and.r(Nat.is_eq(u.instr.tag(x), 0n), U32.is_eq(u.instr.u32(x), c), h),
    u.instr.elim(x, 0n, u.and.l(Nat.is_eq(u.instr.tag(x), 0n), U32.is_eq(u.instr.u32(x), c), h)))

def u.chk_get(+c: U32, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 1n) && U32.is_eq(u.instr.u32(x), c)

def u.chk_get.go(+c: U32, +x: Wa.Wasm.Instr, +h2: {U32.is_eq(u.instr.u32(x), c) == True{} : Bool},
  el: u.InstrAt(1n, x)) -> {x == Wa.Wasm.Instr.local_get{c} : Wa.Wasm.Instr}:
  (+n, +ex) = el
  +hn = {(%ex : {U32.is_eq(u.instr.u32(_), c) == True{} : Bool}; h2) : {U32.is_eq(n, c) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.local_get{n}, Wa.Wasm.Instr.local_get{c}, ex,
    Equal.cong(U32, Wa.Wasm.Instr, z => Wa.Wasm.Instr.local_get{z}, n, c, Y.U32.eq(n, c, hn)))

def u.chk_get.ok(+c: U32, +x: Wa.Wasm.Instr, +h: {u.chk_get(c, x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.local_get{c} : Wa.Wasm.Instr}:
  u.chk_get.go(c, x, u.and.r(Nat.is_eq(u.instr.tag(x), 1n), U32.is_eq(u.instr.u32(x), c), h),
    u.instr.elim(x, 1n, u.and.l(Nat.is_eq(u.instr.tag(x), 1n), U32.is_eq(u.instr.u32(x), c), h)))

def u.chk_set(+c: U32, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 2n) && U32.is_eq(u.instr.u32(x), c)

def u.chk_set.go(+c: U32, +x: Wa.Wasm.Instr, +h2: {U32.is_eq(u.instr.u32(x), c) == True{} : Bool},
  el: u.InstrAt(2n, x)) -> {x == Wa.Wasm.Instr.local_set{c} : Wa.Wasm.Instr}:
  (+n, +ex) = el
  +hn = {(%ex : {U32.is_eq(u.instr.u32(_), c) == True{} : Bool}; h2) : {U32.is_eq(n, c) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.local_set{n}, Wa.Wasm.Instr.local_set{c}, ex,
    Equal.cong(U32, Wa.Wasm.Instr, z => Wa.Wasm.Instr.local_set{z}, n, c, Y.U32.eq(n, c, hn)))

def u.chk_set.ok(+c: U32, +x: Wa.Wasm.Instr, +h: {u.chk_set(c, x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.local_set{c} : Wa.Wasm.Instr}:
  u.chk_set.go(c, x, u.and.r(Nat.is_eq(u.instr.tag(x), 2n), U32.is_eq(u.instr.u32(x), c), h),
    u.instr.elim(x, 2n, u.and.l(Nat.is_eq(u.instr.tag(x), 2n), U32.is_eq(u.instr.u32(x), c), h)))

def u.chk_op_eq(+x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 3n) && Nat.is_eq(u.op.tag(u.instr.op_of(x)), 0n)

def u.chk_op_eq.go(+x: Wa.Wasm.Instr, +h2: {Nat.is_eq(u.op.tag(u.instr.op_of(x)), 0n) == True{} : Bool},
  el: u.InstrAt(3n, x)) -> {x == Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}} : Wa.Wasm.Instr}:
  (+o, +ex) = el
  +ho = {(%ex : {Nat.is_eq(u.op.tag(u.instr.op_of(_)), 0n) == True{} : Bool}; h2) : {Nat.is_eq(u.op.tag(o), 0n) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.op{o}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, ex,
    Equal.cong(Wa.Wasm.Op, Wa.Wasm.Instr, z => Wa.Wasm.Instr.op{z}, o, Wa.Wasm.Op.eq{}, u.op.eq.ok(o, ho)))

def u.chk_op_eq.ok(+x: Wa.Wasm.Instr, +h: {u.chk_op_eq(x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}} : Wa.Wasm.Instr}:
  u.chk_op_eq.go(x, u.and.r(Nat.is_eq(u.instr.tag(x), 3n), Nat.is_eq(u.op.tag(u.instr.op_of(x)), 0n), h),
    u.instr.elim(x, 3n, u.and.l(Nat.is_eq(u.instr.tag(x), 3n), Nat.is_eq(u.op.tag(u.instr.op_of(x)), 0n), h)))

def u.chk_op_ne(+x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 3n) && Nat.is_eq(u.op.tag(u.instr.op_of(x)), 1n)

def u.chk_op_ne.go(+x: Wa.Wasm.Instr, +h2: {Nat.is_eq(u.op.tag(u.instr.op_of(x)), 1n) == True{} : Bool},
  el: u.InstrAt(3n, x)) -> {x == Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}} : Wa.Wasm.Instr}:
  (+o, +ex) = el
  +ho = {(%ex : {Nat.is_eq(u.op.tag(u.instr.op_of(_)), 1n) == True{} : Bool}; h2) : {Nat.is_eq(u.op.tag(o), 1n) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.op{o}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, ex,
    Equal.cong(Wa.Wasm.Op, Wa.Wasm.Instr, z => Wa.Wasm.Instr.op{z}, o, Wa.Wasm.Op.ne{}, u.op.ne.ok(o, ho)))

def u.chk_op_ne.ok(+x: Wa.Wasm.Instr, +h: {u.chk_op_ne(x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}} : Wa.Wasm.Instr}:
  u.chk_op_ne.go(x, u.and.r(Nat.is_eq(u.instr.tag(x), 3n), Nat.is_eq(u.op.tag(u.instr.op_of(x)), 1n), h),
    u.instr.elim(x, 3n, u.and.l(Nat.is_eq(u.instr.tag(x), 3n), Nat.is_eq(u.op.tag(u.instr.op_of(x)), 1n), h)))

def u.chk_br(+q: Nat, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 5n) && Nat.is_eq(U32.to_nat(u.instr.u32(x)), 1n+q)

def u.chk_br.go(+q: Nat, +x: Wa.Wasm.Instr, +h2: {Nat.is_eq(U32.to_nat(u.instr.u32(x)), 1n+q) == True{} : Bool},
  el: u.InstrAt(5n, x)) ->
  u.EXU(l => S.P2({U32.to_nat(l) == 1n+q : Nat}, {x == Wa.Wasm.Instr.br{l} : Wa.Wasm.Instr})):
  (+l, +ex) = el
  +hl = {(%ex : {Nat.is_eq(U32.to_nat(u.instr.u32(_)), 1n+q) == True{} : Bool}; h2) : {Nat.is_eq(U32.to_nat(l), 1n+q) == True{} : Bool}}
  (l, (u.nat.eq(U32.to_nat(l), 1n+q, hl), ex))

def u.chk_br.ok(+q: Nat, +x: Wa.Wasm.Instr, +h: {u.chk_br(q, x) == True{} : Bool}) ->
  u.EXU(l => S.P2({U32.to_nat(l) == 1n+q : Nat}, {x == Wa.Wasm.Instr.br{l} : Wa.Wasm.Instr})):
  u.chk_br.go(q, x, u.and.r(Nat.is_eq(u.instr.tag(x), 5n), Nat.is_eq(U32.to_nat(u.instr.u32(x)), 1n+q), h),
    u.instr.elim(x, 5n, u.and.l(Nat.is_eq(u.instr.tag(x), 5n), Nat.is_eq(U32.to_nat(u.instr.u32(x)), 1n+q), h)))

def u.chk_br_if(+c: U32, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 6n) && U32.is_eq(u.instr.u32(x), c)

def u.chk_br_if.go(+c: U32, +x: Wa.Wasm.Instr, +h2: {U32.is_eq(u.instr.u32(x), c) == True{} : Bool},
  el: u.InstrAt(6n, x)) -> {x == Wa.Wasm.Instr.br_if{c} : Wa.Wasm.Instr}:
  (+l, +ex) = el
  +hl = {(%ex : {U32.is_eq(u.instr.u32(_), c) == True{} : Bool}; h2) : {U32.is_eq(l, c) == True{} : Bool}}
  Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.br_if{l}, Wa.Wasm.Instr.br_if{c}, ex,
    Equal.cong(U32, Wa.Wasm.Instr, z => Wa.Wasm.Instr.br_if{z}, l, c, Y.U32.eq(l, c, hl)))

def u.chk_br_if.ok(+c: U32, +x: Wa.Wasm.Instr, +h: {u.chk_br_if(c, x) == True{} : Bool}) -> {x == Wa.Wasm.Instr.br_if{c} : Wa.Wasm.Instr}:
  u.chk_br_if.go(c, x, u.and.r(Nat.is_eq(u.instr.tag(x), 6n), U32.is_eq(u.instr.u32(x), c), h),
    u.instr.elim(x, 6n, u.and.l(Nat.is_eq(u.instr.tag(x), 6n), U32.is_eq(u.instr.u32(x), c), h)))

def u.is_exit_body(+q: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x1, r1}:
      match r1:
        case Nil{}:
          False{}
        case Con{x2, r2}:
          match r2:
            case Nil{}:
              False{}
            case Con{x3, r3}:
              match r3:
                case Nil{}:
                  u.chk_const(1, x1) && u.chk_set(2, x2) && u.chk_br(q, x3)
                case Con{_, _}:
                  False{}

def u.ExitBody(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>) -> Data:
  u.EXU(br_l => S.P2({U32.to_nat(br_l) == 1n+q : Nat}, {xs == [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}] : List<&2, Wa.Wasm.Instr>}))

def u.exit_body.fin(+q: Nat, +x1: Wa.Wasm.Instr, +x2: Wa.Wasm.Instr, +x3: Wa.Wasm.Instr,
  e1: {x1 == Wa.Wasm.Instr.const{1} : Wa.Wasm.Instr}, e2: {x2 == Wa.Wasm.Instr.local_set{2} : Wa.Wasm.Instr},
  r3: u.EXU(br_l => S.P2({U32.to_nat(br_l) == 1n+q : Nat}, {x3 == Wa.Wasm.Instr.br{br_l} : Wa.Wasm.Instr}))) ->
  u.ExitBody(q, [x1, x2, x3]):
  (+br_l, (ebr, e3)) = r3
  (br_l, (ebr,
    (%e1 : {[x1, x2, x3] == [_, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}] : List<&2, Wa.Wasm.Instr>};
     %e2 : {[x1, x2, x3] == [x1, _, Wa.Wasm.Instr.br{br_l}] : List<&2, Wa.Wasm.Instr>};
     %e3 : {[x1, x2, x3] == [x1, x2, _] : List<&2, Wa.Wasm.Instr>}; {==})))

def u.exit_body.ok(+q: Nat, xs: List<&2, Wa.Wasm.Instr>, +h: {u.is_exit_body(q, xs) == True{} : Bool}) ->
  u.ExitBody(q, xs):
  match xs:
    case Nil{}:
      Empty.absurd(u.ExitBody(q, Nil{}), N.false_ne_true(h))
    case Con{+x1, r1}:
      match r1:
        case Nil{}:
          Empty.absurd(u.ExitBody(q, [x1]), N.false_ne_true(h))
        case Con{+x2, r2}:
          match r2:
            case Nil{}:
              Empty.absurd(u.ExitBody(q, [x1, x2]), N.false_ne_true(h))
            case Con{+x3, r3}:
              match r3:
                case Nil{}:
                  +h12 = u.and.l(u.chk_const(1, x1) && u.chk_set(2, x2), u.chk_br(q, x3), h)
                  u.exit_body.fin(q, x1, x2, x3,
                    u.chk_const.ok(1, x1, u.and.l(u.chk_const(1, x1), u.chk_set(2, x2), h12)),
                    u.chk_set.ok(2, x2, u.and.r(u.chk_const(1, x1), u.chk_set(2, x2), h12)),
                    u.chk_br.ok(q, x3, u.and.r(u.chk_const(1, x1) && u.chk_set(2, x2), u.chk_br(q, x3), h)))
                case Con{x4, r4}:
                  Empty.absurd(u.ExitBody(q, Con{x1, Con{x2, Con{x3, Con{x4, r4}}}}), N.false_ne_true(h))

def u.chk_exit_blk(+q: Nat, +x: Wa.Wasm.Instr) -> Bool:
  Nat.is_eq(u.instr.tag(x), 4n) && u.is_empty_bt(u.instr.bt_of(x)) && u.is_exit_body(q, u.instr.body_of(x))

def u.ExitBlk(+q: Nat, +x: Wa.Wasm.Instr) -> Data:
  u.EXU(br_l => S.P2({U32.to_nat(br_l) == 1n+q : Nat}, {x == Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]} : Wa.Wasm.Instr}))

def u.chk_exit_blk.fin(+q: Nat, +x: Wa.Wasm.Instr, +bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>,
  ex: {x == Wa.Wasm.Instr.block{bt, body} : Wa.Wasm.Instr}, ebt: {bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype},
  rb: u.ExitBody(q, body)) ->
  u.ExitBlk(q, x):
  (+br_l, (ebr, ebd)) = rb
  (br_l, (ebr, Equal.trans(Wa.Wasm.Instr, x, Wa.Wasm.Instr.block{bt, body},
    Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}, ex,
    (%ebt : {Wa.Wasm.Instr.block{bt, body} == Wa.Wasm.Instr.block{_, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]} : Wa.Wasm.Instr};
     %ebd : {Wa.Wasm.Instr.block{bt, body} == Wa.Wasm.Instr.block{bt, _} : Wa.Wasm.Instr}; {==}))))

def u.chk_exit_blk.go(+q: Nat, +x: Wa.Wasm.Instr,
  +hbt: {u.is_empty_bt(u.instr.bt_of(x)) == True{} : Bool},
  +hbd: {u.is_exit_body(q, u.instr.body_of(x)) == True{} : Bool},
  el: u.InstrAt(4n, x)) ->
  u.ExitBlk(q, x):
  (+bt, (+body, +ex)) = el
  +ebt = u.empty_bt.eq(bt, {(%ex : {u.is_empty_bt(u.instr.bt_of(_)) == True{} : Bool}; hbt) : {u.is_empty_bt(bt) == True{} : Bool}})
  u.chk_exit_blk.fin(q, x, bt, body, ex, ebt,
    u.exit_body.ok(q, body, {(%ex : {u.is_exit_body(q, u.instr.body_of(_)) == True{} : Bool}; hbd) : {u.is_exit_body(q, body) == True{} : Bool}}))

def u.chk_exit_blk.ok(+q: Nat, +x: Wa.Wasm.Instr, +h: {u.chk_exit_blk(q, x) == True{} : Bool}) ->
  u.ExitBlk(q, x):
  +h12 = u.and.l(Nat.is_eq(u.instr.tag(x), 4n) && u.is_empty_bt(u.instr.bt_of(x)), u.is_exit_body(q, u.instr.body_of(x)), h)
  u.chk_exit_blk.go(q, x, u.and.r(Nat.is_eq(u.instr.tag(x), 4n), u.is_empty_bt(u.instr.bt_of(x)), h12),
    u.and.r(Nat.is_eq(u.instr.tag(x), 4n) && u.is_empty_bt(u.instr.bt_of(x)), u.is_exit_body(q, u.instr.body_of(x)), h),
    u.instr.elim(x, 4n, u.and.l(Nat.is_eq(u.instr.tag(x), 4n), u.is_empty_bt(u.instr.bt_of(x)), h12)))

def u.is_exit_rest(+q: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x1, r1}:
      match r1:
        case Nil{}:
          False{}
        case Con{x2, r2}:
          match r2:
            case Nil{}:
              False{}
            case Con{x3, r3}:
              match r3:
                case Nil{}:
                  False{}
                case Con{x4, r4}:
                  match r4:
                    case Nil{}:
                      u.chk_const(4294967295, x1) && u.chk_op_ne(x2) && Nat.is_eq(u.instr.tag(x3), 6n) && u.chk_exit_blk(q, x4)
                    case Con{_, _}:
                      False{}

def u.ExitRest(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>) -> Data:
  u.EXU(b0 => u.EXU(br_l => S.P2({U32.to_nat(br_l) == 1n+q : Nat},
    {xs == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
      Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>})))

def u.exit_rest.fin(+q: Nat, +x1: Wa.Wasm.Instr, +x2: Wa.Wasm.Instr, +x3: Wa.Wasm.Instr, +x4: Wa.Wasm.Instr,
  e1: {x1 == Wa.Wasm.Instr.const{4294967295} : Wa.Wasm.Instr}, e2: {x2 == Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}} : Wa.Wasm.Instr},
  r3: u.InstrAt(6n, x3), r4: u.ExitBlk(q, x4)) ->
  u.ExitRest(q, [x1, x2, x3, x4]):
  (+b0, e3) = r3
  (+br_l, (ebr, e4)) = r4
  (b0, (br_l, (ebr,
    (%e1 : {[x1, x2, x3, x4] == [_, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
        Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>};
     %e2 : {[x1, x2, x3, x4] == [x1, _, Wa.Wasm.Instr.br_if{b0},
        Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>};
     %e3 : {[x1, x2, x3, x4] == [x1, x2, _,
        Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>};
     %e4 : {[x1, x2, x3, x4] == [x1, x2, x3, _] : List<&2, Wa.Wasm.Instr>}; {==}))))

def u.exit_rest.ok(+q: Nat, xs: List<&2, Wa.Wasm.Instr>, +h: {u.is_exit_rest(q, xs) == True{} : Bool}) ->
  u.ExitRest(q, xs):
  match xs:
    case Nil{}:
      Empty.absurd(u.ExitRest(q, Nil{}), N.false_ne_true(h))
    case Con{+x1, r1}:
      match r1:
        case Nil{}:
          Empty.absurd(u.ExitRest(q, [x1]), N.false_ne_true(h))
        case Con{+x2, r2}:
          match r2:
            case Nil{}:
              Empty.absurd(u.ExitRest(q, [x1, x2]), N.false_ne_true(h))
            case Con{+x3, r3}:
              match r3:
                case Nil{}:
                  Empty.absurd(u.ExitRest(q, [x1, x2, x3]), N.false_ne_true(h))
                case Con{+x4, r4}:
                  match r4:
                    case Nil{}:
                      +h123 = u.and.l(u.chk_const(4294967295, x1) && u.chk_op_ne(x2) && Nat.is_eq(u.instr.tag(x3), 6n), u.chk_exit_blk(q, x4), h)
                      +h12 = u.and.l(u.chk_const(4294967295, x1) && u.chk_op_ne(x2), Nat.is_eq(u.instr.tag(x3), 6n), h123)
                      u.exit_rest.fin(q, x1, x2, x3, x4,
                        u.chk_const.ok(4294967295, x1, u.and.l(u.chk_const(4294967295, x1), u.chk_op_ne(x2), h12)),
                        u.chk_op_ne.ok(x2, u.and.r(u.chk_const(4294967295, x1), u.chk_op_ne(x2), h12)),
                        u.instr.elim(x3, 6n, u.and.r(u.chk_const(4294967295, x1) && u.chk_op_ne(x2), Nat.is_eq(u.instr.tag(x3), 6n), h123)),
                        u.chk_exit_blk.ok(q, x4, u.and.r(u.chk_const(4294967295, x1) && u.chk_op_ne(x2) && Nat.is_eq(u.instr.tag(x3), 6n), u.chk_exit_blk(q, x4), h)))
                    case Con{x5, r5}:
                      Empty.absurd(u.ExitRest(q, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, r5}}}}}), N.false_ne_true(h))

def u.grow_ok.go(xs: List<&2, Wa.Wasm.Instr>, +q: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}:
          u.is_exit_rest(q, rest)
        case Wa.Wasm.Instr.block{_, body}:
          u.grow_ok.go(body, 1n+q) && u.grow_ok.go(rest, q)
        case Wa.Wasm.Instr.loop{_, body}:
          u.grow_ok.go(body, 1n+q) && u.grow_ok.go(rest, q)
        case _:
          u.grow_ok.go(rest, q)

def u.grow_ok(+q: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  u.grow_ok.go(xs, q)

def u.is_get2(xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x1, r1}:
      match r1:
        case Nil{}:
          u.chk_get(2, x1)
        case Con{_, _}:
          False{}

def u.get2.eq(xs: List<&2, Wa.Wasm.Instr>, h: {u.is_get2(xs) == True{} : Bool}) ->
  {xs == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>}:
  match xs:
    case Nil{}:
      Empty.absurd({Nil{} == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))
    case Con{+x1, r1}:
      match r1:
        case Nil{}:
          Equal.cong(Wa.Wasm.Instr, List<&2, Wa.Wasm.Instr>, z => [z], x1, Wa.Wasm.Instr.local_get{2}, u.chk_get.ok(2, x1, h))
        case Con{x2, r2}:
          Empty.absurd({Con{x1, Con{x2, r2}} == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))

def u.top_ok(xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}:
          False{}
        case Wa.Wasm.Instr.block{bt, +body}:
          Bool.pick(Bool, u.is_empty_bt(bt) && u.is_get2(rest), u.grow_ok(0n, body), u.no_grow(body) && u.top_ok(rest))
        case Wa.Wasm.Instr.loop{_, body}:
          u.no_grow(body) && u.top_ok(rest)
        case _:
          u.top_ok(rest)

def u.exit_rest.grow_ok.go(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>, ok: u.ExitRest(q, xs)) ->
  {u.grow_ok(q, xs) == True{} : Bool}:
  (+b0, (+br_l, (_, eq_xs))) = ok
  %Equal.sym(List<&2, Wa.Wasm.Instr>, xs,
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
     Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], eq_xs) :
    {u.grow_ok(q, _) == True{} : Bool}
  {==}

def u.exit_rest.grow_ok(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>, +h: {u.is_exit_rest(q, xs) == True{} : Bool}) ->
  {u.grow_ok(q, xs) == True{} : Bool}:
  u.exit_rest.grow_ok.go(q, xs, u.exit_rest.ok(q, xs, h))

def u.no_grow.opt(lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>) -> Bool:
  match lp:
    case None{}:
      True{}
    case Some{body}:
      u.no_grow(body)

def u.grow_ok.opt(q: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>) -> Bool:
  match lp:
    case None{}:
      True{}
    case Some{body}:
      u.grow_ok(q, body)

def u.PreLabs(ls: List<&2, Wa.Wasm.Label>) -> Type:
  match ls:
    case Nil{}:
      Empty
    case Con{Wa.Wasm.Label{_, lp, af, _}, Nil{}}:
      {u.top_ok(af) == True{} : Bool} & {u.no_grow.opt(lp) == True{} : Bool}
    case Con{Wa.Wasm.Label{_, lp, af, _}, Con{l2, ls2}}:
      {u.no_grow(af) == True{} : Bool} & ({u.no_grow.opt(lp) == True{} : Bool} & u.PreLabs(Con{l2, ls2}))

def u.InLabs(q: Nat, ls: List<&2, Wa.Wasm.Label>) -> Type:
  match q ls:
    case 0n Con{Wa.Wasm.Label{n, lp, af, _}, Nil{}}:
      {n == 0n : Nat} & ({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>} & {af == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>})
    case 1n+p Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      {u.grow_ok(p, af) == True{} : Bool} & ({u.grow_ok.opt(1n+p, lp) == True{} : Bool} & u.InLabs(p, outer))
    case _ _:
      Empty

def u.RunInv(fr: Wa.Wasm.Frame) -> Type:
  match fr:
    case Wa.Wasm.Frame{code, labels, results, _, locals}:
      {results == 1n : Nat} & ({Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool} &
        Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(code) == True{} : Bool},
        Or({u.no_grow(code) == True{} : Bool} & u.PreLabs(labels),
          &q:Nat -> ({u.grow_ok(q, code) == True{} : Bool} & u.InLabs(q, labels)))))

def u.in_drop_q(q: Nat, ls: List<&2, Wa.Wasm.Label>, h: u.InLabs(q, ls)) ->
  &h_rl:Nat -> {List.drop(&2, Wa.Wasm.Label, ls, q) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], h_rl}] : List<&2, Wa.Wasm.Label>}:
  match q ls:
    case 0n Nil{}:
      Empty.absurd(&h_rl:Nat -> {Nil{} == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], h_rl}] : List<&2, Wa.Wasm.Label>}, h)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hrl}, Nil{}}:
      (en, (elp, eaf)) = h
      (hrl, (%en : {[Wa.Wasm.Label{n, lp, af, hrl}] == [Wa.Wasm.Label{_, None{}, [Wa.Wasm.Instr.local_get{2}], hrl}] : List<&2, Wa.Wasm.Label>};
             %elp : {[Wa.Wasm.Label{n, lp, af, hrl}] == [Wa.Wasm.Label{n, _, [Wa.Wasm.Instr.local_get{2}], hrl}] : List<&2, Wa.Wasm.Label>};
             %eaf : {[Wa.Wasm.Label{n, lp, af, hrl}] == [Wa.Wasm.Label{n, lp, _, hrl}] : List<&2, Wa.Wasm.Label>}; {==}))
    case 0n Con{_, Con{_, _}}:
      Empty.absurd(&h_rl:Nat -> {ls == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], h_rl}] : List<&2, Wa.Wasm.Label>}, h)
    case 1n+p Nil{}:
      Empty.absurd(&h_rl:Nat -> {Nil{} == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], h_rl}] : List<&2, Wa.Wasm.Label>}, h)
    case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      (_, (_, ho)) = h
      u.in_drop_q(p, outer, ho)

def u.take0(xs: List<&2, U32>) -> {List.take(&2, U32, xs, 0n) == Nil{} : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def u.run.refuse.fin(+q: Nat, +b0: U32, +br_l: U32, +labels: List<&2, Wa.Wasm.Label>,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  ebr: {U32.to_nat(br_l) == 1n+q : Nat},
  eget: {List.get(&2, U32, List.set(&2, U32, locals, 2n, 1), 2n) == Some{1} : Maybe<&2, U32>},
  dr: &h_rl:Nat -> {List.drop(&2, Wa.Wasm.Label, labels, q) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], h_rl}] : List<&2, Wa.Wasm.Label>}) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
      Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}],
      labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})):
  (+hrl, edrop) = dr
  +mm = {Wa.Wasm.Memory{p1, lim1, gs1, B1} : Wa.Wasm.Memory}
  +loc2 = List.set(&2, U32, locals, 2n, 1)
  +code = {[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
    Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>}
  +e10 = Equal.cong(Nat, Wa.Wasm.Call, z => Wa.Wasm.call.go(z, PH.H.TS(),
    Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm),
    Nat.add(extra, 10n), Nat.add(10n, extra), Z.add.comm(extra, 10n))
  (mm, (9n, Equal.trans(Wa.Wasm.Call,
    Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(), Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm),
    Wa.Wasm.call.go(Nat.add(10n, extra), PH.H.TS(), Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm),
    Wa.Wasm.Call.done{[1], mm, 9n}, e10,
    (%Equal.sym(Nat, U32.to_nat(br_l), 1n+q, ebr) : {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(
        Wa.Wasm.call.stepped(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, Con{Wa.Wasm.Label{0n, None{}, Nil{}, Nat.sub(List.length(&2, U32, s), 0n)}, labels}, _), 1n, s, loc2, mm),
          g => m => Wa.Wasm.call.go(Nat.add(3n, extra), PH.H.TS(), g, m)))))))) == Wa.Wasm.Call.done{[1], mm, 9n} : Wa.Wasm.Call};
     %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, labels, q), [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hrl}], edrop) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.plus(
          Wa.Wasm.call.stepped(Wa.Wasm.step.br(_, 1n, s, loc2, mm),
            g => m => Wa.Wasm.call.go(Nat.add(3n, extra), PH.H.TS(), g, m)))))))) == Wa.Wasm.Call.done{[1], mm, 9n} : Wa.Wasm.Call};
     %Equal.sym(List<&2, U32>, List.take(&2, U32, List.append(&2, U32, List.take(&2, U32, s, 0n), List.drop(&2, U32, s, Nat.sub(List.length(&2, U32, s), hrl))), 0n), Nil{},
        u.take0(List.append(&2, U32, List.take(&2, U32, s, 0n), List.drop(&2, U32, s, Nat.sub(List.length(&2, U32, s), hrl))))) :
        {Wa.Wasm.Call.done{List.reverse.go(&2, U32, _, [Maybe.default(&2, U32, List.get(&2, U32, loc2, 2n), 0)]), mm, 9n} == Wa.Wasm.Call.done{[1], mm, 9n} : Wa.Wasm.Call};
     %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, loc2, 2n), Some{1}, eget) :
        {Wa.Wasm.Call.done{[Maybe.default(&2, U32, _, 0)], mm, 9n} == Wa.Wasm.Call.done{[1], mm, 9n} : Wa.Wasm.Call};
     {==}))))

def u.run.refuse.go.ok(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hin: u.InLabs(q, labels), ok: u.ExitRest(q, xs)) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{xs, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})):
  (+b0, (+br_l, (ebr, eq_xs))) = ok
  %Equal.sym(List<&2, Wa.Wasm.Instr>, xs,
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
     Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], eq_xs) :
    u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
      Wa.Wasm.Frame{_, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
      Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call}))
  u.run.refuse.fin(q, b0, br_l, labels, s, locals, p1, lim1, gs1, B1, extra, ebr, u.get.set2(locals, 1, hloc), u.in_drop_q(q, labels, hin))

def u.run.refuse.go(+q: Nat, +xs: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +hrest: {u.is_exit_rest(q, xs) == True{} : Bool},
  hin: u.InLabs(q, labels)) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{xs, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})):
  u.run.refuse.go.ok(q, xs, labels, s, locals, p1, lim1, gs1, B1, extra, hloc, hin, u.exit_rest.ok(q, xs, hrest))

def u.run.refuse.case(+rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hcase: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool},
         Or({u.no_grow(Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.PreLabs(labels),
           &q:Nat -> ({u.grow_ok(q, Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.InLabs(q, labels))))) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})):
  match hcase:
    case Inl{(_, htop)}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})), N.false_ne_true(htop))
    case Inr{Inl{(hng, _)}}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})), N.false_ne_true(hng))
    case Inr{Inr{(+q, (hrest, hin))}}:
      u.run.refuse.go(q, rest, labels, s, locals, p1, lim1, gs1, B1, extra, hloc, hrest, hin)

def u.run.refuse(+rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hinv: u.RunInv(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals})) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call})):
  (eres, (hloc, hcase)) = hinv
  %Equal.sym(Nat, results, 1n, eres) : u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, _, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[1], mm, steps} : Wa.Wasm.Call}))
  u.run.refuse.case(rest, labels, s, locals, p1, lim1, gs1, B1, extra, hloc, hcase)

def u.IsNext(s: Wa.Wasm.Step) -> Data:
  match s:
    case Wa.Wasm.Step.next{_, _}:
      Unit
    case _:
      Empty

def u.step.next.inj(s: Wa.Wasm.Step, -fr: Wa.Wasm.Frame, -m: Wa.Wasm.Memory,
  e: {s == Wa.Wasm.Step.next{fr, m} : Wa.Wasm.Step}) -> u.IsNext(s):
  %Equal.sym(Wa.Wasm.Step, s, Wa.Wasm.Step.next{fr, m}, e) : u.IsNext(_)
  Unit{}

def u.step.fr(s: Wa.Wasm.Step) -> Wa.Wasm.Frame:
  match s:
    case Wa.Wasm.Step.next{fr, _}:
      fr
    case _:
      Wa.Wasm.Frame{[], [], 0n, [], []}

def u.next.fr(+fr1: Wa.Wasm.Frame, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +m2: Wa.Wasm.Memory,
  e: {Wa.Wasm.Step.next{fr1, m1} == Wa.Wasm.Step.next{fr2, m2} : Wa.Wasm.Step}) -> {fr1 == fr2 : Wa.Wasm.Frame}:
  Equal.cong(Wa.Wasm.Step, Wa.Wasm.Frame, z => u.step.fr(z), Wa.Wasm.Step.next{fr1, m1}, Wa.Wasm.Step.next{fr2, m2}, e)

def u.run.inv.rw(+fr1: Wa.Wasm.Frame, +fr2: Wa.Wasm.Frame, e: {fr1 == fr2 : Wa.Wasm.Frame}, h: u.RunInv(fr1)) -> u.RunInv(fr2):
  %e : u.RunInv(_)
  h

def u.run.mode.rest(+code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(code) == True{} : Bool},
      Or({u.no_grow(code) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, code) == True{} : Bool} & u.InLabs(q, labels))))) ->
  u.RunInv(Wa.Wasm.Frame{code, labels, results, stack, locals}):
  (eres, (hloc, hm))

def u.run.step.set(+i: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.set(i, rest, labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match stack:
    case Nil{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Con{+v, +s}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, List.set(&2, U32, locals, U32.to_nat(i), v)}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, List.set(&2, U32, locals, U32.to_nat(i), v)}, m1, fr2, mem2, e),
        (eres, ({(%Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), u.len.set(locals, U32.to_nat(i), v)) :
          {Nat.is_lt(2n, _) == True{} : Bool}; hloc) : {Nat.is_lt(2n, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v))) == True{} : Bool}}, hm)))

def u.run.step.tee(+i: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.tee(i, rest, labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match stack:
    case Nil{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Con{+v, +s}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, List.set(&2, U32, locals, U32.to_nat(i), v)}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, List.set(&2, U32, locals, U32.to_nat(i), v)}, m1, fr2, mem2, e),
        (eres, ({(%Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), u.len.set(locals, U32.to_nat(i), v)) :
          {Nat.is_lt(2n, _) == True{} : Bool}; hloc) : {Nat.is_lt(2n, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v))) == True{} : Bool}}, hm)))

def u.run.step.peeked(pk: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.peeked(pk, p, lim, [], rest, labels, results, s, locals) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match pk:
    case Wa.Wasm.Peek{+v, +B2}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, Wa.Wasm.Memory{p, lim, [], B2}, fr2, mem2, e),
        (eres, (hloc, hm)))

def u.run.step.loaded(ok: Bool, wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match ok:
    case False{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p, lim, [], B}}, fr2, mem2, e))
    case True{}:
      u.run.step.peeked(Wa.Wasm.load.of(wide, B, ea), p, lim, rest, labels, results, s, locals, fr2, mem2, eres, hloc, hm, e)

def u.run.step.stored(ok: Bool, wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match ok:
    case False{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p, lim, [], B}}, fr2, mem2, e))
    case True{}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, locals}, Wa.Wasm.Memory{p, lim, [], Wa.Wasm.store.of(wide, B, ea, v)}, fr2, mem2, e),
        (eres, (hloc, hm)))

def u.run.step.within(in: Bool, +p: U32, +n: U32, +lim: U32, +B: Wa.Wasm.Bytes, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.within(in, p, n, lim, [], B, rest, labels, results, s, locals) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match in:
    case True{}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, Wa.Wasm.Memory{n, lim, [], B}, fr2, mem2, e),
        (eres, (hloc, hm)))
    case False{}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, [], B}, fr2, mem2, e),
        (eres, (hloc, hm)))

def u.IsNilLab(ls: List<&2, Wa.Wasm.Label>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case _:
      Empty

def u.run.step.end.hm(+n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  outer: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({Con{Wa.Wasm.Label{n, lp, af, h}, outer} == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(Nil{}) == True{} : Bool},
      Or({u.no_grow(Nil{}) == True{} : Bool} & u.PreLabs(Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
        &q:Nat -> ({u.grow_ok(q, Nil{}) == True{} : Bool} & u.InLabs(q, Con{Wa.Wasm.Label{n, lp, af, h}, outer}))))) ->
  u.RunInv(Wa.Wasm.Frame{af, outer, results, stack, locals}):
  match outer hm:
    case Nil{} Inl{(enil, _)}:
      Empty.absurd(u.RunInv(Wa.Wasm.Frame{af, Nil{}, results, stack, locals}),
        (%Equal.sym(List<&2, Wa.Wasm.Label>, Con{Wa.Wasm.Label{n, lp, af, h}, Nil{}}, Nil{}, enil) : u.IsNilLab(_); Unit{}))
    case Con{l2, ls2} Inl{(enil, _)}:
      Empty.absurd(u.RunInv(Wa.Wasm.Frame{af, Con{l2, ls2}, results, stack, locals}),
        (%Equal.sym(List<&2, Wa.Wasm.Label>, Con{Wa.Wasm.Label{n, lp, af, h}, Con{l2, ls2}}, Nil{}, enil) : u.IsNilLab(_); Unit{}))
    case Nil{} Inr{Inl{(_, hpre)}}:
      (htop, _) = hpre
      (eres, (hloc, Inl{({==}, htop)}))
    case Con{l2, ls2} Inr{Inl{(_, hpre)}}:
      (hng, (_, hpre2)) = hpre
      (eres, (hloc, Inr{Inl{(hng, hpre2)}}))
    case Nil{} Inr{Inr{(0n, (_, hin))}}:
      (_, (_, eaf)) = hin
      (eres, (hloc, Inl{({==}, (%Equal.sym(List<&2, Wa.Wasm.Instr>, af, [Wa.Wasm.Instr.local_get{2}], eaf) : {u.top_ok(_) == True{} : Bool}; {==}))}))
    case Nil{} Inr{Inr{(1n+p, (_, hin))}}:
      (hg, (_, ho)) = hin
      (eres, (hloc, Inr{Inr{(p, (hg, ho))}}))
    case Con{l2, ls2} Inr{Inr{(0n, (_, hin))}}:
      Empty.absurd(u.RunInv(Wa.Wasm.Frame{af, Con{l2, ls2}, results, stack, locals}), hin)
    case Con{l2, ls2} Inr{Inr{(1n+p, (_, hin))}}:
      (hg, (_, ho)) = hin
      (eres, (hloc, Inr{Inr{(p, (hg, ho))}}))

def u.run.step.end(labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(Nil{}) == True{} : Bool},
      Or({u.no_grow(Nil{}) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, Nil{}) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.end(labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match labels:
    case Nil{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e))
    case Con{Wa.Wasm.Label{+n, +lp, +af, +h}, +outer}:
      u.run.inv.rw(Wa.Wasm.Frame{af, outer, results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, outer, results, stack, locals}, m1, fr2, mem2, e),
        u.run.step.end.hm(n, lp, af, h, outer, results, stack, locals, eres, hloc, hm))

def u.OptPreLabs(ds: List<&2, Wa.Wasm.Label>) -> Type:
  match ds:
    case Nil{}:
      Unit
    case Con{l, outer}:
      u.PreLabs(Con{l, outer})

def u.drop.pre.nil(kp: Nat) -> u.OptPreLabs(List.drop(&2, Wa.Wasm.Label, Nil{}, kp)):
  match kp:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def u.drop.pre(k: Nat, ls: List<&2, Wa.Wasm.Label>, h: u.PreLabs(ls)) ->
  u.OptPreLabs(List.drop(&2, Wa.Wasm.Label, ls, k)):
  match k ls:
    case 0n Nil{}:
      Unit{}
    case 0n Con{_, _}:
      h
    case 1n+_ Nil{}:
      Unit{}
    case 1n+kp Con{Wa.Wasm.Label{_, _, _, _}, Nil{}}:
      u.drop.pre.nil(kp)
    case 1n+kp Con{Wa.Wasm.Label{_, _, _, _}, Con{l2, ls2}}:
      (_, (_, h2)) = h
      u.drop.pre(kp, Con{l2, ls2}, h2)

def u.OptInLabs(ds: List<&2, Wa.Wasm.Label>) -> Type:
  match ds:
    case Nil{}:
      Unit
    case Con{l, outer}:
      &q2:Nat -> u.InLabs(q2, Con{l, outer})

def u.drop.in.nil(kp: Nat) -> u.OptInLabs(List.drop(&2, Wa.Wasm.Label, Nil{}, kp)):
  match kp:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def u.drop.in(k: Nat, q: Nat, ls: List<&2, Wa.Wasm.Label>, h: u.InLabs(q, ls)) ->
  u.OptInLabs(List.drop(&2, Wa.Wasm.Label, ls, k)):
  match k q ls:
    case 0n _ Nil{}:
      Unit{}
    case 0n _ Con{_, _}:
      (q, h)
    case 1n+_ _ Nil{}:
      Unit{}
    case 1n+kp 0n Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      match outer:
        case Nil{}:
          u.drop.in.nil(kp)
        case Con{_, _}:
          Empty.absurd(u.OptInLabs(List.drop(&2, Wa.Wasm.Label, outer, kp)), h)
    case 1n+kp 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      (_, (_, ho)) = h
      u.drop.in(kp, p, outer, ho)

def u.run.step.br.pre.go(+n: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  outer: List<&2, Wa.Wasm.Label>, +results: Nat, +kept: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hd: u.PreLabs(Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
  e: {Wa.Wasm.step.br.to(n, lp, af, h, outer, results, kept, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match lp outer:
    case Some{+body} Nil{}:
      (htop, +hng) = hd
      u.run.inv.rw(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Nil{}}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Nil{}}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inl{(hng, (htop, hng))}})))
    case Some{+body} Con{+l2, +ls2}:
      (haf, (+hng, hpre2)) = hd
      u.run.inv.rw(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Con{l2, ls2}}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Con{l2, ls2}}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inl{(hng, (haf, (hng, hpre2)))}})))
    case None{} Nil{}:
      (htop, _) = hd
      u.run.inv.rw(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inl{({==}, htop)})))
    case None{} Con{+l2, +ls2}:
      (hng, (_, hpre2)) = hd
      u.run.inv.rw(Wa.Wasm.Frame{af, Con{l2, ls2}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, Con{l2, ls2}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inl{(hng, hpre2)}})))

def u.run.step.br.pre(ds: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hd: u.OptPreLabs(ds),
  e: {Wa.Wasm.step.br(ds, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match ds:
    case Nil{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e))
    case Con{Wa.Wasm.Label{+n, lp, +af, +h}, +outer}:
      u.run.step.br.pre.go(n, lp, af, h, outer, results,
        List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), h))),
        locals, m1, fr2, mem2, eres, hloc, hd, e)

def u.IsNoneInstrs(lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>) -> Data:
  match lp:
    case None{}:
      Unit
    case _:
      Empty

def u.run.step.br.in.q(+n: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  outer: List<&2, Wa.Wasm.Label>, q2: Nat, +results: Nat, +kept: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hin: u.InLabs(q2, Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
  e: {Wa.Wasm.step.br.to(n, lp, af, h, outer, results, kept, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match lp outer q2:
    case Some{+body} Nil{} 0n:
      (_, (elp, _)) = hin
      Empty.absurd(u.RunInv(fr2),
        (%Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, Some{body}, None{}, elp) : u.IsNoneInstrs(_); Unit{}))
    case Some{+body} Nil{} 1n+p:
      (hgaf, (+hgb, ho)) = hin
      u.run.inv.rw(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Nil{}}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Nil{}}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inr{(1n+p, (hgb, (hgaf, (hgb, ho))))}})))
    case Some{+body} Con{l2, ls2} 0n:
      Empty.absurd(u.RunInv(fr2), hin)
    case Some{+body} Con{+l2, +ls2} 1n+p:
      (hgaf, (+hgb, ho)) = hin
      u.run.inv.rw(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Con{l2, ls2}}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, Con{l2, ls2}}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inr{(1n+p, (hgb, (hgaf, (hgb, ho))))}})))
    case None{} Nil{} 0n:
      (_, (_, eaf)) = hin
      u.run.inv.rw(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inl{({==}, (%Equal.sym(List<&2, Wa.Wasm.Instr>, af, [Wa.Wasm.Instr.local_get{2}], eaf) : {u.top_ok(_) == True{} : Bool}; {==}))})))
    case None{} Nil{} 1n+p:
      (hg, (_, ho)) = hin
      u.run.inv.rw(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, Nil{}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inr{(p, (hg, ho))}})))
    case None{} Con{l2, ls2} 0n:
      Empty.absurd(u.RunInv(fr2), hin)
    case None{} Con{+l2, +ls2} 1n+p:
      (hg, (_, ho)) = hin
      u.run.inv.rw(Wa.Wasm.Frame{af, Con{l2, ls2}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, Con{l2, ls2}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inr{(p, (hg, ho))}})))

def u.run.step.br.in.go(+n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +outer: List<&2, Wa.Wasm.Label>, +results: Nat, +kept: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hd: &q2:Nat -> u.InLabs(q2, Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
  e: {Wa.Wasm.step.br.to(n, lp, af, h, outer, results, kept, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  (q2, hin) = hd
  u.run.step.br.in.q(n, lp, af, h, outer, q2, results, kept, locals, m1, fr2, mem2, eres, hloc, hin, e)

def u.run.step.br.in(ds: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hd: u.OptInLabs(ds),
  e: {Wa.Wasm.step.br(ds, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match ds:
    case Nil{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e))
    case Con{Wa.Wasm.Label{+n, lp, +af, +h}, +outer}:
      u.run.step.br.in.go(n, lp, af, h, outer, results,
        List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), h))),
        locals, m1, fr2, mem2, eres, hloc, hd, e)

def u.drop.nil.eq(k: Nat) -> {List.drop(&2, Wa.Wasm.Label, Nil{}, k) == Nil{} : List<&2, Wa.Wasm.Label>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def u.run.step.br(+l: U32, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>}, Or(u.PreLabs(labels), &q:Nat -> u.InLabs(q, labels))),
  e: {Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match hm:
    case Inl{enil}:
      +ed = {(%enil : {Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, _, U32.to_nat(l)), results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}; e) :
        {Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, Nil{}, U32.to_nat(l)), results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}}
      +e0 = {(%u.drop.nil.eq(U32.to_nat(l)) : {Wa.Wasm.step.br(_, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}; ed) :
        {Wa.Wasm.step.br(Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}}
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e0))
    case Inr{Inl{hpre}}:
      u.run.step.br.pre(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, m1, fr2, mem2, eres, hloc,
        u.drop.pre(U32.to_nat(l), labels, hpre), e)
    case Inr{Inr{(+q, hin)}}:
      u.run.step.br.in(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, m1, fr2, mem2, eres, hloc,
        u.drop.in(U32.to_nat(l), q, labels, hin), e)

def u.run.hm.labs(-code: List<&2, Wa.Wasm.Instr>, -labels: List<&2, Wa.Wasm.Label>,
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(code) == True{} : Bool},
      Or({u.no_grow(code) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, code) == True{} : Bool} & u.InLabs(q, labels))))) ->
  Or({labels == Nil{} : List<&2, Wa.Wasm.Label>}, Or(u.PreLabs(labels), &q:Nat -> u.InLabs(q, labels))):
  match hm:
    case Inl{(enil, _)}:
      Inl{enil}
    case Inr{Inl{(_, hpre)}}:
      Inr{Inl{hpre}}
    case Inr{Inr{(q, (_, hin))}}:
      Inr{Inr{(q, hin)}}

def u.run.step.br_if.if(zero: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
      Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match zero:
    case True{}:
      u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, locals}, m1, fr2, mem2, e),
        (eres, (hloc, hm)))
    case False{}:
      u.run.step.br(l, labels, results, s, locals, m1, fr2, mem2, eres, hloc, u.run.hm.labs(rest, labels, hm), e)

def u.run.step.block.top.f(t: Maybe<&2, Wa.Wasm.Type>, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hb: {u.no_grow(body) == True{} : Bool}, hr: {u.top_ok(rest) == True{} : Bool},
  e: {Wa.Wasm.step.block(t, None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match t:
    case None{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Some{Wa.Wasm.Type{+p0, +q0}}:
      +lab = {Wa.Wasm.Label{q0, None{}, rest, Nat.sub(List.length(&2, U32, stack), p0)} : Wa.Wasm.Label}
      u.run.inv.rw(Wa.Wasm.Frame{body, [lab], results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, [lab], results, stack, locals}, m1, fr2, mem2, e),
        (eres, (hloc, Inr{Inl{(hb, (hr, {==}))}})))

def u.run.step.block.top(flag: Bool, +bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +ef: {Bool.and(u.is_empty_bt(bt), u.is_get2(rest)) == flag : Bool},
  +htop: {Bool.pick(Bool, flag, u.grow_ok(0n, body), u.no_grow(body) && u.top_ok(rest)) == True{} : Bool},
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match flag:
    case True{}:
      +ebt = u.empty_bt.eq(bt, u.and.l(u.is_empty_bt(bt), u.is_get2(rest), ef))
      +erest = u.get2.eq(rest, u.and.r(u.is_empty_bt(bt), u.is_get2(rest), ef))
      +e1 = {(%ebt : {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), _), None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}; e) :
        {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), Wa.Wasm.Blocktype.empty{}), None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}}
      +lab = {Wa.Wasm.Label{0n, None{}, rest, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
      u.run.inv.rw(Wa.Wasm.Frame{body, [lab], results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, [lab], results, stack, locals}, m1, fr2, mem2, e1),
        (eres, (hloc, Inr{Inr{(0n, (htop, ({==}, ({==}, erest))))}})))
    case False{}:
      u.run.step.block.top.f(Wa.Wasm.blocktype(PH.H.TS(), bt), body, rest, results, stack, locals, m1, fr2, mem2, eres, hloc,
        u.and.l(u.no_grow(body), u.top_ok(rest), htop), u.and.r(u.no_grow(body), u.top_ok(rest), htop), e)

def u.run.step.block.t.mk(loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +p0: Nat, +q0: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & ({u.no_grow(body) == True{} : Bool} & ({u.top_ok(rest) == True{} : Bool} & {u.no_grow.opt(loop) == True{} : Bool})),
      Or({u.no_grow(body) == True{} : Bool} & ({u.no_grow(rest) == True{} : Bool} & ({u.no_grow.opt(loop) == True{} : Bool} & u.PreLabs(labels))),
        &q:Nat -> ({u.grow_ok(1n+q, body) == True{} : Bool} & ({u.grow_ok(q, rest) == True{} : Bool} & ({u.grow_ok.opt(1n+q, loop) == True{} : Bool} & u.InLabs(q, labels))))))) ->
  u.RunInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.label.of(loop, p0, q0, rest, Nat.sub(List.length(&2, U32, stack), p0)), labels}, results, stack, locals}):
  match loop labels hm:
    case None{} _ Inl{(enil, (hb, (hr, hlp)))}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, enil) : u.RunInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{q0, None{}, rest, Nat.sub(List.length(&2, U32, stack), p0)}, _}, results, stack, locals})
      (eres, (hloc, Inr{Inl{(hb, (hr, hlp))}}))
    case Some{+lb} _ Inl{(enil, (hb, (hr, hlp)))}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, enil) : u.RunInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{p0, Some{lb}, rest, Nat.sub(List.length(&2, U32, stack), p0)}, _}, results, stack, locals})
      (eres, (hloc, Inr{Inl{(hb, (hr, hlp))}}))
    case None{} Nil{} Inr{Inl{(_, (_, (_, hpre)))}}:
      Empty.absurd(u.RunInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{q0, None{}, rest, Nat.sub(List.length(&2, U32, stack), p0)}, Nil{}}, results, stack, locals}), hpre)
    case Some{+lb} Nil{} Inr{Inl{(_, (_, (_, hpre)))}}:
      Empty.absurd(u.RunInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{p0, Some{lb}, rest, Nat.sub(List.length(&2, U32, stack), p0)}, Nil{}}, results, stack, locals}), hpre)
    case None{} Con{l2, ls2} Inr{Inl{(hb, (hr, (hlp, hpre)))}}:
      (eres, (hloc, Inr{Inl{(hb, (hr, (hlp, hpre)))}}))
    case Some{+lb} Con{l2, ls2} Inr{Inl{(hb, (hr, (hlp, hpre)))}}:
      (eres, (hloc, Inr{Inl{(hb, (hr, (hlp, hpre)))}}))
    case None{} _ Inr{Inr{(+q, (hb, (hr, (hlp, hin))))}}:
      (eres, (hloc, Inr{Inr{(1n+q, (hb, (hr, (hlp, hin))))}}))
    case Some{+lb} _ Inr{Inr{(+q, (hb, (hr, (hlp, hin))))}}:
      (eres, (hloc, Inr{Inr{(1n+q, (hb, (hr, (hlp, hin))))}}))

def u.run.step.block.t(t: Maybe<&2, Wa.Wasm.Type>, +loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & ({u.no_grow(body) == True{} : Bool} & ({u.top_ok(rest) == True{} : Bool} & {u.no_grow.opt(loop) == True{} : Bool})),
      Or({u.no_grow(body) == True{} : Bool} & ({u.no_grow(rest) == True{} : Bool} & ({u.no_grow.opt(loop) == True{} : Bool} & u.PreLabs(labels))),
        &q:Nat -> ({u.grow_ok(1n+q, body) == True{} : Bool} & ({u.grow_ok(q, rest) == True{} : Bool} & ({u.grow_ok.opt(1n+q, loop) == True{} : Bool} & u.InLabs(q, labels)))))),
  e: {Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match t:
    case None{}:
      Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Some{Wa.Wasm.Type{+p0, +q0}}:
      +lab = Wa.Wasm.label.of(loop, p0, q0, rest, Nat.sub(List.length(&2, U32, stack), p0))
      u.run.inv.rw(Wa.Wasm.Frame{body, Con{lab, labels}, results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{lab, labels}, results, stack, locals}, m1, fr2, mem2, e),
        u.run.step.block.t.mk(loop, p0, q0, body, rest, labels, results, stack, locals, eres, hloc, hm))

def u.run.hm.grow(+rest: List<&2, Wa.Wasm.Instr>, -labels: List<&2, Wa.Wasm.Label>,
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool},
      Or({u.no_grow(Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.InLabs(q, labels))))) ->
  Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
    Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
      &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))):
  match hm:
    case Inl{(_, htop)}:
      Empty.absurd(Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
        Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
          &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))), N.false_ne_true(htop))
    case Inr{Inl{(hng, _)}}:
      Empty.absurd(Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(rest) == True{} : Bool},
        Or({u.no_grow(rest) == True{} : Bool} & u.PreLabs(labels),
          &q:Nat -> ({u.grow_ok(q, rest) == True{} : Bool} & u.InLabs(q, labels)))), N.false_ne_true(hng))
    case Inr{Inr{(+q, (hrest, hin))}}:
      Inr{Inr{(q, (u.exit_rest.grow_ok(q, rest, hrest), hin))}}

def u.run.step.blk.pre(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +hng: {Bool.and(u.no_grow(body), u.no_grow(rest)) == True{} : Bool}, hpre: u.PreLabs(labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  u.run.step.block.t(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
    Inr{Inl{(u.and.l(u.no_grow(body), u.no_grow(rest), hng), (u.and.r(u.no_grow(body), u.no_grow(rest), hng), ({==}, hpre)))}}, e)

def u.run.step.blk.in(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +q: Nat, +hg: {Bool.and(u.grow_ok(1n+q, body), u.grow_ok(q, rest)) == True{} : Bool}, hin: u.InLabs(q, labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  u.run.step.block.t(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
    Inr{Inr{(q, (u.and.l(u.grow_ok(1n+q, body), u.grow_ok(q, rest), hg), (u.and.r(u.grow_ok(1n+q, body), u.grow_ok(q, rest), hg), ({==}, hin))))}}, e)

def u.run.step.lp.top(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  enil: {labels == Nil{} : List<&2, Wa.Wasm.Label>}, +htop: {Bool.and(u.no_grow(body), u.top_ok(rest)) == True{} : Bool},
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  +hb = u.and.l(u.no_grow(body), u.top_ok(rest), htop)
  +hr = u.and.r(u.no_grow(body), u.top_ok(rest), htop)
  u.run.step.block.t(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
    Inl{(enil, (hb, (hr, hb)))}, e)

def u.run.step.lp.pre(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +hng: {Bool.and(u.no_grow(body), u.no_grow(rest)) == True{} : Bool}, hpre: u.PreLabs(labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  +hb = u.and.l(u.no_grow(body), u.no_grow(rest), hng)
  +hr = u.and.r(u.no_grow(body), u.no_grow(rest), hng)
  u.run.step.block.t(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
    Inr{Inl{(hb, (hr, (hb, hpre)))}}, e)

def u.run.step.lp.in(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  +q: Nat, +hg: {Bool.and(u.grow_ok(1n+q, body), u.grow_ok(q, rest)) == True{} : Bool}, hin: u.InLabs(q, labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  +hb = u.and.l(u.grow_ok(1n+q, body), u.grow_ok(q, rest), hg)
  +hr = u.and.r(u.grow_ok(1n+q, body), u.grow_ok(q, rest), hg)
  u.run.step.block.t(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
    Inr{Inr{(q, (hb, (hr, (hb, hin))))}}, e)

def u.run.step_inv.code(code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hloc: {Nat.is_lt(2n, List.length(&2, U32, locals)) == True{} : Bool},
  hm: Or({labels == Nil{} : List<&2, Wa.Wasm.Label>} & {u.top_ok(code) == True{} : Bool},
      Or({u.no_grow(code) == True{} : Bool} & u.PreLabs(labels),
        &q:Nat -> ({u.grow_ok(q, code) == True{} : Bool} & u.InLabs(q, labels)))),
  e: {Wa.Wasm.step(PH.H.TS(), Wa.Wasm.Frame{code, labels, results, stack, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match code:
    case Nil{}:
      u.run.step.end(labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc, hm, e)
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+n}:
          u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{n, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{n, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, (hloc, hm)))
        case Wa.Wasm.Instr.local_get{+i}:
          +v = Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0)
          u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, (hloc, hm)))
        case Wa.Wasm.Instr.local_set{+i}:
          u.run.step.set(i, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc, hm, e)
        case Wa.Wasm.Instr.local_tee{+i}:
          u.run.step.tee(i, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc, hm, e)
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Con{+b, Con{+a, +s}}:
              u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{Wa.Wasm.op(o, a, b), s}, locals}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{Wa.Wasm.op(o, a, b), s}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, (hloc, hm)))
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Con{+a, +s}:
              u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{Bool.to_u32(U32.is_zero(a)), s}, locals}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{Bool.to_u32(U32.is_zero(a)), s}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, (hloc, hm)))
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+a, +s}:
              u.run.step.loaded(Wa.Wasm.inside(p1, a, o, 4), True{}, U32.add(a, o), rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hm, e)
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+a, +s}:
              u.run.step.loaded(Wa.Wasm.inside(p1, a, o, 1), False{}, U32.add(a, o), rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hm, e)
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Con{+v, Con{+a, +s}}:
              u.run.step.stored(Wa.Wasm.inside(p1, a, o, 4), True{}, U32.add(a, o), v, rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hm, e)
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Con{+v, Con{+a, +s}}:
              u.run.step.stored(Wa.Wasm.inside(p1, a, o, 1), False{}, U32.add(a, o), v, rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hm, e)
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.memory_size{}:
          u.run.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{p1, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{p1, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, (hloc, hm)))
        case Wa.Wasm.Instr.memory_grow{}:
          match stack:
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+d, +s}:
              u.run.step.within(U32.is_ge(U32.add(p1, d), p1) && U32.is_le(U32.add(p1, d), lim1), p1, U32.add(p1, d), lim1, B1,
                rest, labels, results, s, locals, fr2, mem2, eres, hloc, u.run.hm.grow(rest, labels, hm), e)
        case Wa.Wasm.Instr.block{+bt, +body}:
          match hm:
            case Inl{(enil, htop)}:
              u.run.step.block.top(u.is_empty_bt(bt) && u.is_get2(rest), bt, body, rest, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc, {==}, htop,
                {(%enil : {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, _, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}; e) :
                  {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, Nil{}, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}})
            case Inr{Inl{(hng, hpre)}}:
              u.run.step.blk.pre(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hng, hpre, e)
            case Inr{Inr{(q, (hg, hin))}}:
              u.run.step.blk.in(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, q, hg, hin, e)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          match hm:
            case Inl{(enil, htop)}:
              u.run.step.lp.top(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, enil, htop, e)
            case Inr{Inl{(hng, hpre)}}:
              u.run.step.lp.pre(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hng, hpre, e)
            case Inr{Inr{(q, (hg, hin))}}:
              u.run.step.lp.in(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, q, hg, hin, e)
        case Wa.Wasm.Instr.br{+l}:
          u.run.step.br(l, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc,
            u.run.hm.labs(Con{Wa.Wasm.Instr.br{l}, rest}, labels, hm), e)
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}:
              Empty.absurd(u.RunInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+c, +s}:
              u.run.step.br_if.if(U32.is_zero(c), l, rest, labels, results, s, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hloc, hm, e)

def u.run.step_inv(fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  hinv: u.RunInv(fr1),
  e: {Wa.Wasm.step(PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.RunInv(fr2):
  match fr1:
    case Wa.Wasm.Frame{code, labels, results, stack, locals}:
      (eres, (hloc, hm)) = hinv
      u.run.step_inv.code(code, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hloc, hm, e)

# Every Cir.Stmt with nesting depth <= 1000 produces u.grow_ok code
def u.nat.max(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n _:
      b
    case 1n+ap 0n:
      1n+ap
    case 1n+ap 1n+bp:
      1n+u.nat.max(ap, bp)

def u.nat.max.l(a: Nat, b: Nat) -> N.Le(a, u.nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+ap 0n:
      N.le_refl(ap)
    case 1n+ap 1n+bp:
      u.nat.max.l(ap, bp)

def u.nat.max.r(a: Nat, b: Nat) -> N.Le(b, u.nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+ap 0n:
      Unit{}
    case 1n+ap 1n+bp:
      u.nat.max.r(ap, bp)

def u.nat.is_eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      u.nat.is_eq.refl(np)

def u.dep(s: Cr.Cir.Stmt) -> Nat:
  match s:
    case Cr.Cir.Stmt.nop{}:
      0n
    case Cr.Cir.Stmt.set{_, _}:
      0n
    case Cr.Cir.Stmt.store{_, _, _}:
      0n
    case Cr.Cir.Stmt.alloc{_}:
      3n
    case Cr.Cir.Stmt.emit{_}:
      3n
    case Cr.Cir.Stmt.seq{a, b}:
      u.nat.max(u.dep(a), u.dep(b))
    case Cr.Cir.Stmt.if{_, t, e}:
      2n+u.nat.max(u.dep(t), u.dep(e))
    case Cr.Cir.Stmt.while{_, b}:
      2n+u.dep(b)
    case Cr.Cir.Stmt.halt{_}:
      0n

def u.grow_ok.expr(e: Cr.Cir.Expr, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, h: {u.grow_ok(d, acc) == True{} : Bool}) ->
  {u.grow_ok(d, Cr.Cir.code.expr(e, acc)) == True{} : Bool}:
  match e:
    case Cr.Cir.Expr.const{_}:
      h
    case Cr.Cir.Expr.get{_}:
      h
    case Cr.Cir.Expr.op{+o, a, +b}:
      u.grow_ok.expr(a, d, Cr.Cir.code.expr(b, Con{Cr.Cir.i.op(o), acc}), u.grow_ok.expr(b, d, Con{Cr.Cir.i.op(o), acc}, h))
    case Cr.Cir.Expr.eqz{a}:
      u.grow_ok.expr(a, d, Con{Wa.Wasm.Instr.eqz{}, acc}, h)
    case Cr.Cir.Expr.field{k, c}:
      u.grow_ok.expr(c, d, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), h)
    case Cr.Cir.Expr.byte{i}:
      u.grow_ok.expr(i, d, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, h)
    case Cr.Cir.Expr.size{}:
      h

def u.grow_ok.halt(ok: Bool, +s: U32, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, h: {u.grow_ok(d, acc) == True{} : Bool}) ->
  {u.grow_ok(d, Con{Cr.Cir.i.block(Con{Cr.Cir.i.const(s), Con{Cr.Cir.i.set(Cr.Cir.l.status()),
    List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(ok), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])}}), acc}) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      h

def u.grow_ok.and(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def u.le.add_r(+d: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(d, a), Nat.add(d, b)):
  match d:
    case 0n:
      h
    case 1n+dp:
      u.le.add_r(dp, a, b, h)

def u.add.two(+d: Nat, +x: Nat) -> {Nat.add(2n+d, x) == Nat.add(d, 2n+x) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+dp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(2n+dp, x), Nat.add(dp, 2n+x), u.add.two(dp, x))

def u.grow_ok.stmt(s: Cr.Cir.Stmt, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +hd: N.Le(Nat.add(d, u.dep(s)), U32.to_nat(1000)),
  hacc: {u.grow_ok(d, acc) == True{} : Bool}) ->
  {u.grow_ok(d, Cr.Cir.code.stmt(s, d, acc)) == True{} : Bool}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      hacc
    case Cr.Cir.Stmt.set{r, e}:
      u.grow_ok.expr(e, d, Con{Cr.Cir.i.set(Cr.Cir.l.reg(r)), acc}, hacc)
    case Cr.Cir.Stmt.store{+k, c, +v}:
      u.grow_ok.expr(c, d, Cr.Cir.code.at(Cr.Cir.code.expr(v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})),
        u.grow_ok.expr(v, d, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc}, hacc))
    case Cr.Cir.Stmt.alloc{r}:
      +h3 = N.le_rw_l(Nat.add(d, 3n), 3n+d, U32.to_nat(1000), Z.add.comm(d, 3n), hd)
      +etf = M.tofrom(3n+d, 1000, h3)
      +heq = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(3n+d)), 3n+d, etf) : {Nat.is_eq(_, 3n+d) == True{} : Bool}; u.nat.is_eq.refl(3n+d)) :
        {Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d) == True{} : Bool}}
      u.grow_ok.and(Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d) && True{}, u.grow_ok(d, acc),
        u.grow_ok.and(Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d), True{}, heq, {==}), hacc)
    case Cr.Cir.Stmt.emit{+v}:
      +h3 = N.le_rw_l(Nat.add(d, 3n), 3n+d, U32.to_nat(1000), Z.add.comm(d, 3n), hd)
      +etf = M.tofrom(3n+d, 1000, h3)
      +heq = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(3n+d)), 3n+d, etf) : {Nat.is_eq(_, 3n+d) == True{} : Bool}; u.nat.is_eq.refl(3n+d)) :
        {Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d) == True{} : Bool}}
      +hv = u.grow_ok.expr(v, d, Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}}, hacc)
      u.grow_ok.and(Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d) && True{},
        u.grow_ok(d, Cr.Cir.code.expr(v, Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}})),
        u.grow_ok.and(Nat.is_eq(U32.to_nat(U32.from_nat(3n+d)), 3n+d), True{}, heq, {==}), hv)
    case Cr.Cir.Stmt.seq{+a, +b}:
      +ha = N.le_trans(Nat.add(d, u.dep(a)), Nat.add(d, u.nat.max(u.dep(a), u.dep(b))), U32.to_nat(1000),
        u.le.add_r(d, u.dep(a), u.nat.max(u.dep(a), u.dep(b)), u.nat.max.l(u.dep(a), u.dep(b))), hd)
      +hb = N.le_trans(Nat.add(d, u.dep(b)), Nat.add(d, u.nat.max(u.dep(a), u.dep(b))), U32.to_nat(1000),
        u.le.add_r(d, u.dep(b), u.nat.max(u.dep(a), u.dep(b)), u.nat.max.r(u.dep(a), u.dep(b))), hd)
      u.grow_ok.stmt(a, d, Cr.Cir.code.stmt(b, d, acc), ha, u.grow_ok.stmt(b, d, acc, hb, hacc))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +ht0 = N.le_trans(Nat.add(d, 2n+u.dep(t)), Nat.add(d, 2n+u.nat.max(u.dep(t), u.dep(e))), U32.to_nat(1000),
        u.le.add_r(d, 2n+u.dep(t), 2n+u.nat.max(u.dep(t), u.dep(e)), u.nat.max.l(u.dep(t), u.dep(e))), hd)
      +ht = N.le_rw_l(Nat.add(d, 2n+u.dep(t)), Nat.add(2n+d, u.dep(t)), U32.to_nat(1000), Equal.sym(Nat, Nat.add(2n+d, u.dep(t)), Nat.add(d, 2n+u.dep(t)), u.add.two(d, u.dep(t))), ht0)
      +he0 = N.le_trans(Nat.add(d, 2n+u.dep(e)), Nat.add(d, 2n+u.nat.max(u.dep(t), u.dep(e))), U32.to_nat(1000),
        u.le.add_r(d, 2n+u.dep(e), 2n+u.nat.max(u.dep(t), u.dep(e)), u.nat.max.r(u.dep(t), u.dep(e))), hd)
      +he1 = N.le_rw_l(Nat.add(d, 2n+u.dep(e)), Nat.add(2n+d, u.dep(e)), U32.to_nat(1000), Equal.sym(Nat, Nat.add(2n+d, u.dep(e)), Nat.add(d, 2n+u.dep(e)), u.add.two(d, u.dep(e))), he0)
      +he = N.weaken(Nat.add(1n+d, u.dep(e)), U32.to_nat(1000), he1)
      +ok_t = u.grow_ok.expr(c, 2n+d, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(t, 2n+d, [Wa.Wasm.Instr.br{1}])}},
        u.grow_ok.stmt(t, 2n+d, [Wa.Wasm.Instr.br{1}], ht, {==}))
      +ok_e = u.grow_ok.stmt(e, 1n+d, [], he, {==})
      u.grow_ok.and(
        u.grow_ok(2n+d, Cr.Cir.code.expr(c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(t, 2n+d, [Wa.Wasm.Instr.br{1}])}})) && u.grow_ok(1n+d, Cr.Cir.code.stmt(e, 1n+d, [])),
        u.grow_ok(d, acc),
        u.grow_ok.and(u.grow_ok(2n+d, Cr.Cir.code.expr(c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(t, 2n+d, [Wa.Wasm.Instr.br{1}])}})),
          u.grow_ok(1n+d, Cr.Cir.code.stmt(e, 1n+d, [])), ok_t, ok_e),
        hacc)
    case Cr.Cir.Stmt.while{+c, +b}:
      +hb = N.le_rw_l(Nat.add(d, 2n+u.dep(b)), Nat.add(2n+d, u.dep(b)), U32.to_nat(1000), Equal.sym(Nat, Nat.add(2n+d, u.dep(b)), Nat.add(d, 2n+u.dep(b)), u.add.two(d, u.dep(b))), hd)
      +ok_b = u.grow_ok.expr(c, 2n+d, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(b, 2n+d, [Wa.Wasm.Instr.br{0}])}},
        u.grow_ok.stmt(b, 2n+d, [Wa.Wasm.Instr.br{0}], hb, {==}))
      u.grow_ok.and(
        u.grow_ok(2n+d, Cr.Cir.code.expr(c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(b, 2n+d, [Wa.Wasm.Instr.br{0}])}})) && True{},
        u.grow_ok(d, acc),
        u.grow_ok.and(u.grow_ok(2n+d, Cr.Cir.code.expr(c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(b, 2n+d, [Wa.Wasm.Instr.br{0}])}})), True{}, ok_b, {==}),
        hacc)
    case Cr.Cir.Stmt.halt{+s0}:
      u.grow_ok.halt(U32.is_zero(s0), s0, d, acc, hacc)

def u.mach.grow_ok() -> {u.grow_ok(0n, Cr.Cir.code.stmt(Mc.Mach.code(), 0n, [])) == True{} : Bool}:
  u.grow_ok.stmt(Mc.Mach.code(), 0n, [], N.toLe(u.dep(Mc.Mach.code()), U32.to_nat(1000), {==}), {==})

def u.prog.top_ok(+prog: Cr.Cir.Stmt, +regs: Nat, +k: U32,
  hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool}) ->
  {u.top_ok(M.body(Cr.Cir.run(prog, regs, k))) == True{} : Bool}:
  hgrow

# Alloc invariant (after the first 2 steps: locals[2] == 4294967295)
# ------------------------------------------------------------------

def u.is_alloc_rest(xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x1, r1}:
      match r1:
        case Nil{}:
          False{}
        case Con{x2, r2}:
          match r2:
            case Nil{}:
              False{}
            case Con{x3, r3}:
              match r3:
                case Nil{}:
                  u.chk_const(4294967295, x1) && u.chk_op_eq(x2) && u.chk_br_if(1, x3)
                case Con{_, _}:
                  False{}

def u.alloc_rest.ok(xs: List<&2, Wa.Wasm.Instr>, +h: {u.is_alloc_rest(xs) == True{} : Bool}) ->
  {xs == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}:
  match xs:
    case Nil{}:
      Empty.absurd({Nil{} == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))
    case Con{+x1, r1}:
      match r1:
        case Nil{}:
          Empty.absurd({[x1] == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))
        case Con{+x2, r2}:
          match r2:
            case Nil{}:
              Empty.absurd({[x1, x2] == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))
            case Con{+x3, r3}:
              match r3:
                case Nil{}:
                  +h12 = u.and.l(u.chk_const(4294967295, x1) && u.chk_op_eq(x2), u.chk_br_if(1, x3), h)
                  +e1 = u.chk_const.ok(4294967295, x1, u.and.l(u.chk_const(4294967295, x1), u.chk_op_eq(x2), h12))
                  +e2 = u.chk_op_eq.ok(x2, u.and.r(u.chk_const(4294967295, x1), u.chk_op_eq(x2), h12))
                  +e3 = u.chk_br_if.ok(1, x3, u.and.r(u.chk_const(4294967295, x1) && u.chk_op_eq(x2), u.chk_br_if(1, x3), h))
                  %e1 : {[x1, x2, x3] == [_, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
                  %e2 : {[x1, x2, x3] == [x1, _, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
                  %e3 : {[x1, x2, x3] == [x1, x2, _] : List<&2, Wa.Wasm.Instr>}
                  {==}
                case Con{x4, r4}:
                  Empty.absurd({Con{x1, Con{x2, Con{x3, Con{x4, r4}}}} == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}, N.false_ne_true(h))

def u.alloc_code.go(xs: List<&2, Wa.Wasm.Instr>, +d: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.local_set{i}:
          Bool.not(Nat.is_eq(U32.to_nat(i), 2n)) && u.alloc_code.go(rest, d)
        case Wa.Wasm.Instr.local_tee{i}:
          Bool.not(Nat.is_eq(U32.to_nat(i), 2n)) && u.alloc_code.go(rest, d)
        case Wa.Wasm.Instr.memory_grow{}:
          Nat.is_eq(d, 2n) && u.is_alloc_rest(rest)
        case Wa.Wasm.Instr.block{bt, body}:
          match d:
            case 0n:
              u.is_empty_bt(bt) && u.is_get2(rest) && u.alloc_code.go(body, 1n)
            case 1n:
              u.no_grow(rest) && u.alloc_code.go(body, 2n)
            case 2n+_:
              False{}
        case Wa.Wasm.Instr.loop{_, _}:
          False{}
        case _:
          u.alloc_code.go(rest, d)

def u.alloc_code(+d: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  u.alloc_code.go(xs, d)

def u.NoGrowLabs(ls: List<&2, Wa.Wasm.Label>) -> Type:
  match ls:
    case Nil{}:
      Unit
    case Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      {u.no_grow(af) == True{} : Bool} & ({u.no_grow.opt(lp) == True{} : Bool} & u.NoGrowLabs(outer))

def u.AllocLabs(d: Nat, ls: List<&2, Wa.Wasm.Label>) -> Type:
  match d ls:
    case 0n Nil{}:
      Unit
    case 0n Con{_, _}:
      Empty
    case 1n Nil{}:
      Empty
    case 1n Con{Wa.Wasm.Label{n, lp, af, _}, Nil{}}:
      {n == 0n : Nat} & ({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>} & {af == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>})
    case 1n Con{_, Con{_, _}}:
      Empty
    case 2n Nil{}:
      Empty
    case 2n Con{_, Nil{}}:
      Empty
    case 2n Con{Wa.Wasm.Label{_, lp, af, _}, Con{Wa.Wasm.Label{n2, lp2, af2, _}, Nil{}}}:
      {u.no_grow(af) == True{} : Bool} & ({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>} &
        ({n2 == 0n : Nat} & ({lp2 == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>} & {af2 == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>})))
    case 2n Con{_, Con{_, Con{_, _}}}:
      Empty
    case 3n+_ _:
      Empty

def u.AllocInv(fr: Wa.Wasm.Frame) -> Type:
  match fr:
    case Wa.Wasm.Frame{code, labels, results, _, locals}:
      {results == 1n : Nat} &
        Or({u.no_grow(code) == True{} : Bool} & u.NoGrowLabs(labels),
          {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
            &d:Nat -> ({u.alloc_code(d, code) == True{} : Bool} & u.AllocLabs(d, labels)))

def u.alloc.refuse.fin(labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  hal: u.AllocLabs(2n, labels)) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}],
      labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})):
  match labels:
    case Nil{}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}],
          Nil{}, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})), hal)
    case Con{l1, Nil{}}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}],
          [l1], 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})), hal)
    case Con{Wa.Wasm.Label{_, _, _, _}, Con{Wa.Wasm.Label{+n2, +lp2, +af2, +h2}, Nil{}}}:
      (_, (_, (en2, (elp2, eaf2)))) = hal
      +mm = {Wa.Wasm.Memory{p1, lim1, gs1, B1} : Wa.Wasm.Memory}
      +code = {[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
      +e10 = Equal.cong(Nat, Wa.Wasm.Call, z => Wa.Wasm.call.go(z, PH.H.TS(),
        Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm), Nat.add(extra, 10n), Nat.add(10n, extra), Z.add.comm(extra, 10n))
      (mm, (5n, Equal.trans(Wa.Wasm.Call,
        Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(), Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm),
        Wa.Wasm.call.go(Nat.add(10n, extra), PH.H.TS(), Wa.Wasm.Frame{code, labels, 1n, Con{4294967295, s}, locals}, mm),
        Wa.Wasm.Call.done{[4294967295], mm, 5n}, e10,
        (%Equal.sym(Nat, n2, 0n, en2) : {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.stepped(
            Wa.Wasm.step.br([Wa.Wasm.Label{_, lp2, af2, h2}], 1n, s, locals, mm),
            g => m => Wa.Wasm.call.go(Nat.add(7n, extra), PH.H.TS(), g, m)))) == Wa.Wasm.Call.done{[4294967295], mm, 5n} : Wa.Wasm.Call};
         %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp2, None{}, elp2) : {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.stepped(
            Wa.Wasm.step.br([Wa.Wasm.Label{0n, _, af2, h2}], 1n, s, locals, mm),
            g => m => Wa.Wasm.call.go(Nat.add(7n, extra), PH.H.TS(), g, m)))) == Wa.Wasm.Call.done{[4294967295], mm, 5n} : Wa.Wasm.Call};
         %Equal.sym(List<&2, Wa.Wasm.Instr>, af2, [Wa.Wasm.Instr.local_get{2}], eaf2) : {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.stepped(
            Wa.Wasm.step.br([Wa.Wasm.Label{0n, None{}, _, h2}], 1n, s, locals, mm),
            g => m => Wa.Wasm.call.go(Nat.add(7n, extra), PH.H.TS(), g, m)))) == Wa.Wasm.Call.done{[4294967295], mm, 5n} : Wa.Wasm.Call};
         %Equal.sym(List<&2, U32>, List.take(&2, U32, List.append(&2, U32, List.take(&2, U32, s, 0n), List.drop(&2, U32, s, Nat.sub(List.length(&2, U32, s), h2))), 0n), Nil{},
            u.take0(List.append(&2, U32, List.take(&2, U32, s, 0n), List.drop(&2, U32, s, Nat.sub(List.length(&2, U32, s), h2))))) :
            {Wa.Wasm.Call.done{List.reverse.go(&2, U32, _, [Maybe.default(&2, U32, List.get(&2, U32, locals, 2n), 0)]), mm, 5n} == Wa.Wasm.Call.done{[4294967295], mm, 5n} : Wa.Wasm.Call};
         %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, locals, 2n), Some{4294967295}, hl2) :
            {Wa.Wasm.Call.done{[Maybe.default(&2, U32, _, 0)], mm, 5n} == Wa.Wasm.Call.done{[4294967295], mm, 5n} : Wa.Wasm.Call};
         {==}))))
    case Con{l1, Con{l2, Con{l3, ls}}}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}],
          Con{l1, Con{l2, Con{l3, ls}}}, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})), hal)

def u.alloc.refuse.go(+xs: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  hrest: {u.is_alloc_rest(xs) == True{} : Bool},
  hal: u.AllocLabs(2n, labels)) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{xs, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})):
  %Equal.sym(List<&2, Wa.Wasm.Instr>, xs,
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}], u.alloc_rest.ok(xs, hrest)) :
    u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
      Wa.Wasm.Frame{_, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
      Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))
  u.alloc.refuse.fin(labels, s, locals, p1, lim1, gs1, B1, extra, hl2, hal)

def u.alloc.refuse.d(+rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  +dd: Nat, +hac: {Bool.and(Nat.is_eq(dd, 2n), u.is_alloc_rest(rest)) == True{} : Bool}, hal: u.AllocLabs(dd, labels)) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})):
  +edd = u.nat.eq(dd, 2n, u.and.l(Nat.is_eq(dd, 2n), u.is_alloc_rest(rest), hac))
  +hrest = u.and.r(Nat.is_eq(dd, 2n), u.is_alloc_rest(rest), hac)
  u.alloc.refuse.go(rest, labels, s, locals, p1, lim1, gs1, B1, extra, hl2, hrest,
    {(%edd : u.AllocLabs(_, labels); hal) : u.AllocLabs(2n, labels)})

def u.alloc.refuse.case(+rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hcase: Or({u.no_grow(Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.NoGrowLabs(labels),
           {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
             &dd:Nat -> ({u.alloc_code(dd, Con{Wa.Wasm.Instr.memory_grow{}, rest}) == True{} : Bool} & u.AllocLabs(dd, labels)))) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})):
  match hcase:
    case Inl{(hng, _)}:
      Empty.absurd(u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
        Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})), N.false_ne_true(hng))
    case Inr{(hl2, (dd, (hac, hal)))}:
      u.alloc.refuse.d(rest, labels, s, locals, p1, lim1, gs1, B1, extra, hl2, dd, hac, hal)

def u.alloc.refuse(+rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hinv: u.AllocInv(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals})) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call})):
  (eres, hcase) = hinv
  %Equal.sym(Nat, results, 1n, eres) : u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, _, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))
  u.alloc.refuse.case(rest, labels, s, locals, p1, lim1, gs1, B1, extra, hcase)

def u.alloc.inv.rw(+fr1: Wa.Wasm.Frame, +fr2: Wa.Wasm.Frame, e: {fr1 == fr2 : Wa.Wasm.Frame}, h: u.AllocInv(fr1)) -> u.AllocInv(fr2):
  %e : u.AllocInv(_)
  h

def u.alloc_rest.no_grow(+xs: List<&2, Wa.Wasm.Instr>, h: {u.is_alloc_rest(xs) == True{} : Bool}) ->
  {u.no_grow(xs) == True{} : Bool}:
  %Equal.sym(List<&2, Wa.Wasm.Instr>, xs,
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}], u.alloc_rest.ok(xs, h)) :
    {u.no_grow(_) == True{} : Bool}
  {==}

def u.alloc_labs.no_grow(d: Nat, ls: List<&2, Wa.Wasm.Label>, h: u.AllocLabs(d, ls)) -> u.NoGrowLabs(ls):
  match d ls:
    case 0n Nil{}:
      Unit{}
    case 0n Con{l1, r1}:
      Empty.absurd(u.NoGrowLabs(Con{l1, r1}), h)
    case 1n Nil{}:
      Empty.absurd(u.NoGrowLabs(Nil{}), h)
    case 1n Con{Wa.Wasm.Label{_, lp, +af, _}, Nil{}}:
      (_, (elp, eaf)) = h
      ((%Equal.sym(List<&2, Wa.Wasm.Instr>, af, [Wa.Wasm.Instr.local_get{2}], eaf) : {u.no_grow(_) == True{} : Bool}; {==}),
       ((%Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {u.no_grow.opt(_) == True{} : Bool}; {==}), Unit{}))
    case 1n Con{l1, Con{l2, r2}}:
      Empty.absurd(u.NoGrowLabs(Con{l1, Con{l2, r2}}), h)
    case 2n Nil{}:
      Empty.absurd(u.NoGrowLabs(Nil{}), h)
    case 2n Con{l1, Nil{}}:
      Empty.absurd(u.NoGrowLabs([l1]), h)
    case 2n Con{Wa.Wasm.Label{_, lp, +af, _}, Con{Wa.Wasm.Label{_, lp2, +af2, _}, Nil{}}}:
      (haf, (elp, (_, (elp2, eaf2)))) = h
      (haf, ((%Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {u.no_grow.opt(_) == True{} : Bool}; {==}),
        ((%Equal.sym(List<&2, Wa.Wasm.Instr>, af2, [Wa.Wasm.Instr.local_get{2}], eaf2) : {u.no_grow(_) == True{} : Bool}; {==}),
         ((%Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp2, None{}, elp2) : {u.no_grow.opt(_) == True{} : Bool}; {==}), Unit{}))))
    case 2n Con{l1, Con{l2, Con{l3, r3}}}:
      Empty.absurd(u.NoGrowLabs(Con{l1, Con{l2, Con{l3, r3}}}), h)
    case 3n+_ _:
      Empty.absurd(u.NoGrowLabs(ls), h)

def u.drop.nogrow(k: Nat, ls: List<&2, Wa.Wasm.Label>, h: u.NoGrowLabs(ls)) -> u.NoGrowLabs(List.drop(&2, Wa.Wasm.Label, ls, k)):
  match k ls:
    case 0n Nil{}:
      Unit{}
    case 0n Con{_, _}:
      h
    case 1n+_ Nil{}:
      Unit{}
    case 1n+kp Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      (_, (_, ho)) = h
      u.drop.nogrow(kp, outer, ho)

def u.alloc.step.br.ng.go(+n: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +outer: List<&2, Wa.Wasm.Label>, +results: Nat, +kept: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  hd: u.NoGrowLabs(Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
  e: {Wa.Wasm.step.br.to(n, lp, af, h, outer, results, kept, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) -> u.AllocInv(fr2):
  match lp:
    case Some{+body}:
      (haf, (+hlp, ho)) = hd
      u.alloc.inv.rw(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, outer}, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{Wa.Wasm.Label{n, Some{body}, af, h}, outer}, results, kept, locals}, m1, fr2, mem2, e),
        (eres, Inl{(hlp, (haf, (hlp, ho)))}))
    case None{}:
      (haf, (_, ho)) = hd
      u.alloc.inv.rw(Wa.Wasm.Frame{af, outer, results, kept, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{af, outer, results, kept, locals}, m1, fr2, mem2, e),
        (eres, Inl{(haf, ho)}))

def u.alloc.step.br.ng(ds: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat}, hd: u.NoGrowLabs(ds),
  e: {Wa.Wasm.step.br(ds, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) -> u.AllocInv(fr2):
  match ds:
    case Nil{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e))
    case Con{Wa.Wasm.Label{+n, lp, +af, +h}, +outer}:
      u.alloc.step.br.ng.go(n, lp, af, h, outer, results,
        List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), h))),
        locals, m1, fr2, mem2, eres, hd, e)

def u.alloc.hm.ngl(-code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, -locals: List<&2, U32>,
  hm: Or({u.no_grow(code) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, code) == True{} : Bool} & u.AllocLabs(d, labels)))) ->
  u.NoGrowLabs(labels):
  match hm:
    case Inl{(_, hnl)}:
      hnl
    case Inr{(_, (+dd, (_, hal)))}:
      u.alloc_labs.no_grow(dd, labels, hal)

def u.alloc.step.br_if.if(zero: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(rest) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, rest) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match zero:
    case True{}:
      u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, locals}, m1, fr2, mem2, e), (eres, hm))
    case False{}:
      u.alloc.step.br.ng(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, m1, fr2, mem2, eres,
        u.drop.nogrow(U32.to_nat(l), labels, u.alloc.hm.ngl(rest, labels, locals, hm)), e)

def u.alloc.step.within(in: Bool, +p: U32, +n: U32, +lim: U32, +B: Wa.Wasm.Bytes, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat}, +hng: {u.no_grow(rest) == True{} : Bool}, hnl: u.NoGrowLabs(labels),
  e: {Wa.Wasm.step.within(in, p, n, lim, [], B, rest, labels, results, s, locals) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match in:
    case True{}:
      u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, Wa.Wasm.Memory{n, lim, [], B}, fr2, mem2, e),
        (eres, Inl{(hng, hnl)}))
    case False{}:
      u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, [], B}, fr2, mem2, e),
        (eres, Inl{(hng, hnl)}))

def u.alloc.step.block.ng.mk(loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +p0: Nat, +q0: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +eres: {results == 1n : Nat}, +hb: {u.no_grow(body) == True{} : Bool}, +hr: {u.no_grow(rest) == True{} : Bool},
  +hlp: {u.no_grow.opt(loop) == True{} : Bool}, hnl: u.NoGrowLabs(labels)) ->
  u.AllocInv(Wa.Wasm.Frame{body, Con{Wa.Wasm.label.of(loop, p0, q0, rest, Nat.sub(List.length(&2, U32, stack), p0)), labels}, results, stack, locals}):
  match loop:
    case None{}:
      (eres, Inl{(hb, (hr, (hlp, hnl)))})
    case Some{_}:
      (eres, Inl{(hb, (hr, (hlp, hnl)))})

def u.alloc.step.block.ng(t: Maybe<&2, Wa.Wasm.Type>, +loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  +hb: {u.no_grow(body) == True{} : Bool}, +hr: {u.no_grow(rest) == True{} : Bool}, +hlp: {u.no_grow.opt(loop) == True{} : Bool},
  hnl: u.NoGrowLabs(labels),
  e: {Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match t:
    case None{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Some{Wa.Wasm.Type{+p0, +q0}}:
      +lab = Wa.Wasm.label.of(loop, p0, q0, rest, Nat.sub(List.length(&2, U32, stack), p0))
      u.alloc.inv.rw(Wa.Wasm.Frame{body, Con{lab, labels}, results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{lab, labels}, results, stack, locals}, m1, fr2, mem2, e),
        u.alloc.step.block.ng.mk(loop, p0, q0, body, rest, labels, results, stack, locals, eres, hb, hr, hlp, hnl))

def u.alloc.step.block.d1(t: Maybe<&2, Wa.Wasm.Type>, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +n2: Nat, +lp2: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af2: List<&2, Wa.Wasm.Instr>, +h2: Nat,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  +hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  hr: {u.no_grow(rest) == True{} : Bool}, hb: {u.alloc_code(2n, body) == True{} : Bool},
  hal: u.AllocLabs(1n, [Wa.Wasm.Label{n2, lp2, af2, h2}]),
  e: {Wa.Wasm.step.block(t, None{}, body, rest, [Wa.Wasm.Label{n2, lp2, af2, h2}], results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match t:
    case None{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{m1}, fr2, mem2, e))
    case Some{Wa.Wasm.Type{+p0, +q0}}:
      +lab = {Wa.Wasm.Label{q0, None{}, rest, Nat.sub(List.length(&2, U32, stack), p0)} : Wa.Wasm.Label}
      u.alloc.inv.rw(Wa.Wasm.Frame{body, Con{lab, [Wa.Wasm.Label{n2, lp2, af2, h2}]}, results, stack, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{body, Con{lab, [Wa.Wasm.Label{n2, lp2, af2, h2}]}, results, stack, locals}, m1, fr2, mem2, e),
        (eres, Inr{(hl2, (2n, (hb, (hr, ({==}, hal)))))}))

def u.alloc.step.block.d(dd: Nat, +bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +m1: Wa.Wasm.Memory, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  +hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  +hac: {u.alloc_code(dd, Con{Wa.Wasm.Instr.block{bt, body}, rest}) == True{} : Bool},
  hal: u.AllocLabs(dd, labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match dd:
    case 0n:
      match labels:
        case Nil{}:
          +h12 = u.and.l(u.is_empty_bt(bt) && u.is_get2(rest), u.alloc_code(1n, body), hac)
          +ebt = u.empty_bt.eq(bt, u.and.l(u.is_empty_bt(bt), u.is_get2(rest), h12))
          +erest = u.get2.eq(rest, u.and.r(u.is_empty_bt(bt), u.is_get2(rest), h12))
          +hb = u.and.r(u.is_empty_bt(bt) && u.is_get2(rest), u.alloc_code(1n, body), hac)
          +e1 = {(%ebt : {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), _), None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}; e) :
            {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), Wa.Wasm.Blocktype.empty{}), None{}, body, rest, Nil{}, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}}
          +lab = {Wa.Wasm.Label{0n, None{}, rest, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
          u.alloc.inv.rw(Wa.Wasm.Frame{body, [lab], results, stack, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{body, [lab], results, stack, locals}, m1, fr2, mem2, e1),
            (eres, Inr{(hl2, (1n, (hb, ({==}, ({==}, erest)))))}))
        case Con{_, _}:
          Empty.absurd(u.AllocInv(fr2), hal)
    case 1n:
      match labels:
        case Nil{}:
          Empty.absurd(u.AllocInv(fr2), hal)
        case Con{Wa.Wasm.Label{+n2, +lp2, +af2, +h2}, Nil{}}:
          u.alloc.step.block.d1(Wa.Wasm.blocktype(PH.H.TS(), bt), body, rest, n2, lp2, af2, h2, results, stack, locals, m1, fr2, mem2, eres, hl2,
            u.and.l(u.no_grow(rest), u.alloc_code(2n, body), hac), u.and.r(u.no_grow(rest), u.alloc_code(2n, body), hac), hal, e)
        case Con{_, Con{_, _}}:
          Empty.absurd(u.AllocInv(fr2), hal)
    case 2n+_:
      Empty.absurd(u.AllocInv(fr2), N.false_ne_true(hac))

def u.not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, N.false_ne_true(h))

def u.alloc.step.peeked(pk: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(rest) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, rest) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step.peeked(pk, p, lim, [], rest, labels, results, s, locals) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match pk:
    case Wa.Wasm.Peek{+v, +B2}:
      u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, Wa.Wasm.Memory{p, lim, [], B2}, fr2, mem2, e), (eres, hm))

def u.alloc.step.loaded(ok: Bool, wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(rest) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, rest) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match ok:
    case False{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p, lim, [], B}}, fr2, mem2, e))
    case True{}:
      u.alloc.step.peeked(Wa.Wasm.load.of(wide, B, ea), p, lim, rest, labels, results, s, locals, fr2, mem2, eres, hm, e)

def u.alloc.step.stored(ok: Bool, wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(rest) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, rest) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match ok:
    case False{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p, lim, [], B}}, fr2, mem2, e))
    case True{}:
      u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, locals}, fr2,
        u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, locals}, Wa.Wasm.Memory{p, lim, [], Wa.Wasm.store.of(wide, B, ea, v)}, fr2, mem2, e), (eres, hm))

def u.alloc.step.end.ok(+n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +outer: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  hnl: u.NoGrowLabs(Con{Wa.Wasm.Label{n, lp, af, h}, outer}),
  e: {Wa.Wasm.Step.next{Wa.Wasm.Frame{af, outer, results, stack, locals}, m1} == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  (haf, (_, ho)) = hnl
  u.alloc.inv.rw(Wa.Wasm.Frame{af, outer, results, stack, locals}, fr2,
    u.next.fr(Wa.Wasm.Frame{af, outer, results, stack, locals}, m1, fr2, mem2, e),
    (eres, Inl{(haf, ho)}))

def u.alloc.step.end(labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +m1: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(Nil{}) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, Nil{}) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step.end(labels, results, stack, locals, m1) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match labels:
    case Nil{}:
      Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.done{Wa.Wasm.results(stack, results), m1}, fr2, mem2, e))
    case Con{Wa.Wasm.Label{+n, +lp, +af, +h}, +outer}:
      u.alloc.step.end.ok(n, lp, af, h, outer, results, stack, locals, m1, fr2, mem2, eres,
        u.alloc.hm.ngl(Nil{}, Con{Wa.Wasm.Label{n, lp, af, h}, outer}, locals, hm), e)

def u.alloc.hm.set.d(+i: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, -labels: List<&2, Wa.Wasm.Label>, +results: Nat, +st: List<&2, U32>,
  +locals: List<&2, U32>, +eres: {results == 1n : Nat},
  hl2: {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>},
  +dd: Nat, +hac: {(Bool.not(Nat.is_eq(U32.to_nat(i), 2n)) && u.alloc_code(dd, rest)) == True{} : Bool}, hal: u.AllocLabs(dd, labels)) ->
  u.AllocInv(Wa.Wasm.Frame{rest, labels, results, st, List.set(&2, U32, locals, U32.to_nat(i), v)}):
  +hne = u.not.true(Nat.is_eq(U32.to_nat(i), 2n), u.and.l(Bool.not(Nat.is_eq(U32.to_nat(i), 2n)), u.alloc_code(dd, rest), hac))
  +hr = u.and.r(Bool.not(Nat.is_eq(U32.to_nat(i), 2n)), u.alloc_code(dd, rest), hac)
  (eres, Inr{(u.get.set.ne2(locals, U32.to_nat(i), v, 4294967295, hne, hl2), (dd, (hr, hal)))})

def u.alloc.hm.set(+i: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, -labels: List<&2, Wa.Wasm.Label>, +results: Nat, +st: List<&2, U32>,
  +locals: List<&2, U32>, +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(rest) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({(Bool.not(Nat.is_eq(U32.to_nat(i), 2n)) && u.alloc_code(d, rest)) == True{} : Bool} & u.AllocLabs(d, labels)))) ->
  u.AllocInv(Wa.Wasm.Frame{rest, labels, results, st, List.set(&2, U32, locals, U32.to_nat(i), v)}):
  match hm:
    case Inl{(hng, hnl)}:
      (eres, Inl{(hng, hnl)})
    case Inr{(hl2, (dd, (hac, hal)))}:
      u.alloc.hm.set.d(i, v, rest, labels, results, st, locals, eres, hl2, dd, hac, hal)

def u.alloc.step.blk.ng(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  +hng: {Bool.and(u.no_grow(body), u.no_grow(rest)) == True{} : Bool}, hnl: u.NoGrowLabs(labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  u.alloc.step.block.ng(Wa.Wasm.blocktype(PH.H.TS(), bt), None{}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres,
    u.and.l(u.no_grow(body), u.no_grow(rest), hng), u.and.r(u.no_grow(body), u.no_grow(rest), hng), {==}, hnl, e)

def u.alloc.step.lp.ng(+bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  +hng: {Bool.and(u.no_grow(body), u.no_grow(rest)) == True{} : Bool}, hnl: u.NoGrowLabs(labels),
  e: {Wa.Wasm.step.block(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  +hb = u.and.l(u.no_grow(body), u.no_grow(rest), hng)
  +hr = u.and.r(u.no_grow(body), u.no_grow(rest), hng)
  u.alloc.step.block.ng(Wa.Wasm.blocktype(PH.H.TS(), bt), Some{body}, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hb, hr, hb, hnl, e)

def u.alloc.step_inv.code(code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory, +eres: {results == 1n : Nat},
  hm: Or({u.no_grow(code) == True{} : Bool} & u.NoGrowLabs(labels),
        {List.get(&2, U32, locals, 2n) == Some{4294967295} : Maybe<&2, U32>} &
          &d:Nat -> ({u.alloc_code(d, code) == True{} : Bool} & u.AllocLabs(d, labels))),
  e: {Wa.Wasm.step(PH.H.TS(), Wa.Wasm.Frame{code, labels, results, stack, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match code:
    case Nil{}:
      u.alloc.step.end(labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hm, e)
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+n}:
          u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{n, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{n, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, hm))
        case Wa.Wasm.Instr.local_get{+i}:
          +v = Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0)
          u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, hm))
        case Wa.Wasm.Instr.local_set{+i}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+v, +s}:
              +loc2 = List.set(&2, U32, locals, U32.to_nat(i), v)
              u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, s, loc2}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, s, loc2}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e),
                u.alloc.hm.set(i, v, rest, labels, results, s, locals, eres, hm))
        case Wa.Wasm.Instr.local_tee{+i}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+v, +s}:
              +loc2 = List.set(&2, U32, locals, U32.to_nat(i), v)
              u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, loc2}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{v, s}, loc2}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e),
                u.alloc.hm.set(i, v, rest, labels, results, Con{v, s}, locals, eres, hm))
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Con{+b, Con{+a, +s}}:
              u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{Wa.Wasm.op(o, a, b), s}, locals}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{Wa.Wasm.op(o, a, b), s}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, hm))
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Con{+a, +s}:
              u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{Bool.to_u32(U32.is_zero(a)), s}, locals}, fr2,
                u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{Bool.to_u32(U32.is_zero(a)), s}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, hm))
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+a, +s}:
              u.alloc.step.loaded(Wa.Wasm.inside(p1, a, o, 4), True{}, U32.add(a, o), rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hm, e)
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+a, +s}:
              u.alloc.step.loaded(Wa.Wasm.inside(p1, a, o, 1), False{}, U32.add(a, o), rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hm, e)
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Con{+v, Con{+a, +s}}:
              u.alloc.step.stored(Wa.Wasm.inside(p1, a, o, 4), True{}, U32.add(a, o), v, rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hm, e)
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Con{+v, Con{+a, +s}}:
              u.alloc.step.stored(Wa.Wasm.inside(p1, a, o, 1), False{}, U32.add(a, o), v, rest, labels, results, s, locals, p1, lim1, B1, fr2, mem2, eres, hm, e)
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{_, Nil{}}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
        case Wa.Wasm.Instr.memory_size{}:
          u.alloc.inv.rw(Wa.Wasm.Frame{rest, labels, results, Con{p1, stack}, locals}, fr2,
            u.next.fr(Wa.Wasm.Frame{rest, labels, results, Con{p1, stack}, locals}, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, e), (eres, hm))
        case Wa.Wasm.Instr.memory_grow{}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+d, +s}:
              match hm:
                case Inl{(hng, _)}:
                  Empty.absurd(u.AllocInv(fr2), N.false_ne_true(hng))
                case Inr{(_, (+dd, (hac, hal)))}:
                  +hrest = u.and.r(Nat.is_eq(dd, 2n), u.is_alloc_rest(rest), hac)
                  u.alloc.step.within(U32.is_ge(U32.add(p1, d), p1) && U32.is_le(U32.add(p1, d), lim1), p1, U32.add(p1, d), lim1, B1,
                    rest, labels, results, s, locals, fr2, mem2, eres, u.alloc_rest.no_grow(rest, hrest), u.alloc_labs.no_grow(dd, labels, hal), e)
        case Wa.Wasm.Instr.block{+bt, +body}:
          match hm:
            case Inl{(hng, hnl)}:
              u.alloc.step.blk.ng(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hng, hnl, e)
            case Inr{(hl2, (dd, (hac, hal)))}:
              u.alloc.step.block.d(dd, bt, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hl2, hac, hal, e)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          match hm:
            case Inl{(hng, hnl)}:
              u.alloc.step.lp.ng(bt, body, rest, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hng, hnl, e)
            case Inr{(_, (_, (hac, _)))}:
              Empty.absurd(u.AllocInv(fr2), N.false_ne_true(hac))
        case Wa.Wasm.Instr.br{+l}:
          u.alloc.step.br.ng(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres,
            u.drop.nogrow(U32.to_nat(l), labels, u.alloc.hm.ngl(Con{Wa.Wasm.Instr.br{l}, rest}, labels, locals, hm)), e)
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}:
              Empty.absurd(u.AllocInv(fr2), u.step.next.inj(Wa.Wasm.Step.trap{Wa.Wasm.Memory{p1, lim1, [], B1}}, fr2, mem2, e))
            case Con{+c, +s}:
              u.alloc.step.br_if.if(U32.is_zero(c), l, rest, labels, results, s, locals, Wa.Wasm.Memory{p1, lim1, [], B1}, fr2, mem2, eres, hm, e)

def u.alloc.step_inv(fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  hinv: u.AllocInv(fr1),
  e: {Wa.Wasm.step(PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.AllocInv(fr2):
  match fr1:
    case Wa.Wasm.Frame{code, labels, results, stack, locals}:
      (eres, hm) = hinv
      u.alloc.step_inv.code(code, labels, results, stack, locals, p1, lim1, B1, fr2, mem2, eres, hm, e)

# Lockstep on Wasm.call.go (mode True = Run, mode False = Alloc)
def u.ModeInv(mode: Bool, fr: Wa.Wasm.Frame) -> Type:
  match mode:
    case True{}:
      u.RunInv(fr)
    case False{}:
      u.AllocInv(fr)

def u.mode.fail(mode: Bool) -> U32:
  match mode:
    case True{}:
      1
    case False{}:
      4294967295

def u.mode.step_inv(mode: Bool, +fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +B1: Wa.Wasm.Bytes, +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  hinv: u.ModeInv(mode, fr1),
  e: {Wa.Wasm.step(PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.ModeInv(mode, fr2):
  match mode:
    case True{}:
      u.run.step_inv(fr1, p1, lim1, B1, fr2, mem2, hinv, e)
    case False{}:
      u.alloc.step_inv(fr1, p1, lim1, B1, fr2, mem2, hinv, e)

def u.mode.refuse(mode: Bool, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>,
  +locals: List<&2, U32>, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +extra: Nat,
  hinv: u.ModeInv(mode, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals})) ->
  u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(extra, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p1, lim1, gs1, B1}) ==
    Wa.Wasm.Call.done{[u.mode.fail(mode)], mm, steps} : Wa.Wasm.Call})):
  match mode:
    case True{}:
      u.run.refuse(rest, labels, results, d, s, locals, p1, lim1, gs1, B1, extra, hinv)
    case False{}:
      u.alloc.refuse(rest, labels, results, d, s, locals, p1, lim1, gs1, B1, extra, hinv)

def u.Lock(+f: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +B2: Wa.Wasm.Bytes, +used: Nat, +fail: U32) -> Data:
  S.OR(
    S.EX(k => {Wa.Wasm.call.go(Nat.add(f, 10n), PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(f, 10n), PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}) ==
        Wa.Wasm.Call.done{[fail], mm, steps} : Wa.Wasm.Call})))))

def u.lockstep.next(+fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +k0: Nat, +B1: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +B2: Wa.Wasm.Bytes, +used1: Nat, +used: Nat, +fail: U32,
  +es1: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  +eused: {1n+used1 == used : Nat},
  rec: u.Lock(fp, fr1, p1, lim1, S.Drop(k0, gs), B1, rs, p2, lim2, B2, used1, fail)) ->
  u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, fail):
  match rec:
    case Inl{q}:
      (+k1, ec) = q
      Inl{(Nat.add(k0, k1),
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}),
            Wa.Wasm.Step.next{fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}}, es1) :
          {Wa.Wasm.call.stepped(_, g => m => Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), g, m)) ==
            Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(Nat.add(k0, k1), gs), B2}, used} : Wa.Wasm.Call};
          %Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k0, k1), gs), S.Drop(k1, S.Drop(k0, gs)), S.drop.add(k0, gs, k1)) :
            {Wa.Wasm.call.plus(Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1})) ==
              Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, _, B2}, used} : Wa.Wasm.Call};
          %eused : {Wa.Wasm.call.plus(Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1})) ==
              Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k1, S.Drop(k0, gs)), B2}, _} : Wa.Wasm.Call};
          Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
            Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}),
            Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k1, S.Drop(k0, gs)), B2}, used1}, ec)))}
    case Inr{q}:
      (+k1, (hg, (+mm, (+steps, ec)))) = q
      Inr{(Nat.add(k0, k1), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k0, k1)), List.get(&2, Bool, S.Drop(k0, gs), k1), Some{False{}},
        S.get.add(k0, gs, k1), hg), (mm, (1n+steps,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}),
            Wa.Wasm.Step.next{fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}}, es1) :
          {Wa.Wasm.call.stepped(_, g => m => Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), g, m)) == Wa.Wasm.Call.done{[fail], mm, 1n+steps} : Wa.Wasm.Call};
          Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
            Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}),
            Wa.Wasm.Call.done{[fail], mm, steps}, ec))))))}

def u.lockstep.refuse(+fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +B2: Wa.Wasm.Bytes, +used: Nat, +fail: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>,
  egr: {Wa.Wasm.grants(gs) == False{} : Bool},
  es1: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}) ==
    Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step},
  rf: u.EXM(mm => S.EX(steps => {Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(),
    Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}) ==
    Wa.Wasm.Call.done{[fail], mm, steps} : Wa.Wasm.Call}))) ->
  u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, fail):
  (+mm, (+steps, ec)) = rf
  Inr{(0n, (S.grants.false(gs, egr), (mm, (1n+steps,
    (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}),
        Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}}, es1) :
      {Wa.Wasm.call.stepped(_, g => m => Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), g, m)) == Wa.Wasm.Call.done{[fail], mm, 1n+steps} : Wa.Wasm.Call};
      Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
        Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}),
        Wa.Wasm.Call.done{[fail], mm, steps}, ec))))))}

def u.lockstep.step.next(+mode: Bool,
  +fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  +fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes, +k0: Nat,
  hinv1: u.ModeInv(mode, fr1),
  egs0: {gs1 == [] : List<&2, Bool>},
  es1n: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{fr1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  inv: S.EX(used1 => S.P2({Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, gs1, B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}, {1n+used1 == used : Nat})),
  ih: @+fr1a:Wa.Wasm.Frame -> @+p1a:U32 -> @+lim1a:U32 -> @+gs1a:List<&2, Bool> -> @+B1a:Wa.Wasm.Bytes -> @+gs2n:List<&2, Bool> -> @+used1:Nat ->
    u.ModeInv(mode, fr1a) -> {Wa.Wasm.call.go(fp, PH.H.TS(), fr1a, Wa.Wasm.Memory{p1a, lim1a, [], B1a}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2n, B2}, used1} : Wa.Wasm.Call} ->
    u.Lock(fp, fr1a, p1a, lim1a, gs1a, B1a, rs, p2, lim2, B2, used1, u.mode.fail(mode))) ->
  u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)):
  (+used1, (ec0, eused)) = inv
  u.lockstep.next(fp, fr, p, lim, gs, B, fr1, p1, lim1, k0, B1, rs, p2, lim2, B2, used1, used, u.mode.fail(mode), es1n, eused,
    ih(fr1, p1, lim1, S.Drop(k0, gs), B1, gs2, used1, hinv1,
      {(%egs0 : {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, _, B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}; ec0) :
        {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}}))

def u.lockstep.step.in(+mode: Bool,
  +fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  hinv: u.ModeInv(mode, fr),
  s0: Wa.Wasm.Step,
  +k0: Nat,
  +es0: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  es1: u.SyncOf(s0, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}), S.Drop(k0, gs)),
  +ed: {Wa.Wasm.call.stepped(s0, g => m => Wa.Wasm.call.go(fp, PH.H.TS(), g, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call},
  ih: @+fr1:Wa.Wasm.Frame -> @+p1:U32 -> @+lim1:U32 -> @+gs1:List<&2, Bool> -> @+B1:Wa.Wasm.Bytes -> @+gs2n:List<&2, Bool> -> @+used1:Nat ->
    u.ModeInv(mode, fr1) -> {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2n, B2}, used1} : Wa.Wasm.Call} ->
    u.Lock(fp, fr1, p1, lim1, gs1, B1, rs, p2, lim2, B2, used1, u.mode.fail(mode))) ->
  u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)):
  match s0:
    case Wa.Wasm.Step.done{+rs1, Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      +ers = Equal.cong(Wa.Wasm.Call, List<&2, U32>, z => u.done.rs(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, gs1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, ed)
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, gs1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, ed)
      +en = Equal.cong(Wa.Wasm.Call, Nat, z => u.done.steps(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, gs1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, ed)
      +ep = Equal.cong(Wa.Wasm.Memory, U32, z => u.mem.p(z), Wa.Wasm.Memory{p1, lim1, gs1, B1}, Wa.Wasm.Memory{p2, lim2, gs2, B2}, em)
      +el = Equal.cong(Wa.Wasm.Memory, U32, z => u.mem.lim(z), Wa.Wasm.Memory{p1, lim1, gs1, B1}, Wa.Wasm.Memory{p2, lim2, gs2, B2}, em)
      +eB = Equal.cong(Wa.Wasm.Memory, Wa.Wasm.Bytes, z => u.mem.B(z), Wa.Wasm.Memory{p1, lim1, gs1, B1}, Wa.Wasm.Memory{p2, lim2, gs2, B2}, em)
      Inl{(k0,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}),
            Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}}, es1) :
          {Wa.Wasm.call.stepped(_, g => m => Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), g, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call};
          %ers : {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{_, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call};
          %ep : {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{_, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call};
          %el : {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, _, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call};
          %eB : {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), _}, used} : Wa.Wasm.Call};
          %en : {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, S.Drop(k0, gs), B1}, _} : Wa.Wasm.Call};
          {==}))}
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      Empty.absurd(u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)),
        u.call.done.inj(Wa.Wasm.Call.trap{Wa.Wasm.Memory{p1, lim1, gs1, B1}}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case Wa.Wasm.Step.next{+fr1, Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      (egs0, es1n) = es1
      u.lockstep.step.next(mode, fp, fr, p, lim, gs, B, rs, p2, lim2, gs2, B2, used, fr1, p1, lim1, gs1, B1, k0,
        u.mode.step_inv(mode, fr, p, lim, B, fr1, Wa.Wasm.Memory{p1, lim1, gs1, B1}, hinv, es0), egs0, es1n,
        u.call.plus.inv(Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, gs1, B1}), rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed), ih)

def u.lockstep.step(+mode: Bool,
  +fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  hinv: u.ModeInv(mode, fr),
  +s0: Wa.Wasm.Step,
  +es0: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  sync: S.OR(
    S.EX(k0 => u.SyncOf(s0, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}), S.Drop(k0, gs))),
    u.Refused(fr, p, lim, gs, B, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, gs, B}))),
  +ed: {Wa.Wasm.call.stepped(s0, g => m => Wa.Wasm.call.go(fp, PH.H.TS(), g, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call},
  ih: @+fr1:Wa.Wasm.Frame -> @+p1:U32 -> @+lim1:U32 -> @+gs1:List<&2, Bool> -> @+B1:Wa.Wasm.Bytes -> @+gs2n:List<&2, Bool> -> @+used1:Nat ->
    u.ModeInv(mode, fr1) -> {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2n, B2}, used1} : Wa.Wasm.Call} ->
    u.Lock(fp, fr1, p1, lim1, gs1, B1, rs, p2, lim2, B2, used1, u.mode.fail(mode))) ->
  u.Lock(1n+fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)):
  match sync:
    case Inr{r}:
      (+rest, (+labels, (+results, (+d, (+s, (+locals, (efr, (egr, es1)))))))) = r
      u.lockstep.refuse(fp, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode), rest, labels, results, s, locals, egr, es1,
        u.mode.refuse(mode, rest, labels, results, d, s, locals, p, lim, List.drop(&2, Bool, gs, 1n), B, fp,
          {(%efr : u.ModeInv(mode, _); hinv) : u.ModeInv(mode, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals})}))
    case Inl{q}:
      (+k0, es1) = q
      u.lockstep.step.in(mode, fp, fr, p, lim, gs, B, rs, p2, lim2, gs2, B2, used, hinv, s0, k0, es0, es1, ed, ih)

def u.lockstep(+mode: Bool,
  +f: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  hinv: u.ModeInv(mode, fr),
  +ed: {Wa.Wasm.call.go(f, PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call}) ->
  u.Lock(f, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)):
  match f:
    case 0n:
      Empty.absurd(u.Lock(0n, fr, p, lim, gs, B, rs, p2, lim2, B2, used, u.mode.fail(mode)),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case 1n+fp:
      u.lockstep.step(mode, fp, fr, p, lim, gs, B, rs, p2, lim2, gs2, B2, used, hinv,
        Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), {==}, u.step.sync(fr, p, lim, gs, B), ed,
        fr1 => p1 => lim1 => gs1 => B1 => gs2n => used1 => h1 => ed1 =>
          u.lockstep(mode, fp, fr1, p1, lim1, gs1, B1, rs, p2, lim2, gs2n, B2, used1, h1, ed1))

def u.alloc.after2(+k: U32) -> List<&2, Wa.Wasm.Instr>:
  +a = Cr.Cir.input.at(k)
  [Cr.Cir.i.const(a), Cr.Cir.i.get(0), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.set(1),
   Cr.Cir.i.block([
     Cr.Cir.i.get(1), Cr.Cir.i.const(a), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.get(1), Cr.Cir.i.const(4294967280), Cr.Cir.i.op(Wa.Wasm.Op.gt_u{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.get(1), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Cr.Cir.i.const(16), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}),
     Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.set(3),
     Cr.Cir.i.block([
       Cr.Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
       Cr.Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
       Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}]),
     Cr.Cir.i.const(a), Cr.Cir.i.set(2)]),
   Cr.Cir.i.get(2)]

def u.alloc.lock.of(+fp: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +B2: Wa.Wasm.Bytes, +used2: Nat, +used: Nat,
  eused: {2n+used2 == used : Nat},
  lk: u.Lock(fp, Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, p0, lim, gs, B0, rs, p2, lim2, B2, used2, 4294967295)) ->
  S.OR(
    S.EX(k0 => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))):
  match lk:
    case Inl{(+k0, ec)}:
      Inl{(k0, (%eused : {Wa.Wasm.call.plus(Wa.Wasm.call.plus(Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(),
          Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, Wa.Wasm.Memory{p0, lim, gs, B0}))) ==
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, _} : Wa.Wasm.Call};
        Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(Wa.Wasm.call.plus(z)),
          Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, Wa.Wasm.Memory{p0, lim, gs, B0}),
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used2}, ec)))}
    case Inr{(+k0, (hg, (+mm, (+steps, ec))))}:
      Inr{(k0, (hg, (mm, (2n+steps,
        Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(Wa.Wasm.call.plus(z)),
          Wa.Wasm.call.go(Nat.add(fp, 10n), PH.H.TS(), Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, Wa.Wasm.Memory{p0, lim, gs, B0}),
          Wa.Wasm.Call.done{[4294967295], mm, steps}, ec)))))}

def u.alloc.lock.s2(+fp: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +u1: Nat, +used: Nat,
  eu1: {1n+u1 == used : Nat},
  p2inv: S.EX(u2 => S.P2({Wa.Wasm.call.go(fp, PH.H.TS(), Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, Wa.Wasm.Memory{p0, lim, [], B0}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, u2} : Wa.Wasm.Call}, {1n+u2 == u1 : Nat}))) ->
  S.OR(
    S.EX(k0 => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))):
  (+u2, (e2, eu2)) = p2inv
  +fr2 = {Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]} : Wa.Wasm.Frame}
  +eused = Equal.trans(Nat, 2n+u2, 1n+u1, used, Equal.cong(Nat, Nat, z => 1n+z, 1n+u2, u1, eu2), eu1)
  hinv = {({==}, Inr{({==}, (0n, ({==}, Unit{})))}) : u.AllocInv(fr2)}
  u.alloc.lock.of(fp, k, len, p0, lim, gs, B0, rs, p2, lim2, B2, u2, used, eused,
    u.lockstep(False{}, fp, fr2, p0, lim, gs, B0, rs, p2, lim2, gs2, B2, u2, hinv, e2))

def u.alloc.lock.s1(+fp: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  p1inv: S.EX(u1 => S.P2({Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, PH.H.TS(), Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]}, Wa.Wasm.Memory{p0, lim, [], B0})) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, u1} : Wa.Wasm.Call}, {1n+u1 == used : Nat}))) ->
  S.OR(
    S.EX(k0 => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call(Nat.add(2n+fp, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))):
  (+u1, (e1, eu1)) = p1inv
  +fr2 = {Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]} : Wa.Wasm.Frame}
  u.alloc.lock.s2(fp, k, len, p0, lim, gs, B0, rs, p2, lim2, gs2, B2, u1, used, eu1,
    u.call.plus.inv(Wa.Wasm.call.go(fp, PH.H.TS(), fr2, Wa.Wasm.Memory{p0, lim, [], B0}), rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, u1, e1))

def u.alloc.lock(+f: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  ed: {Wa.Wasm.call(f, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, [], B0}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call}) ->
  S.OR(
    S.EX(k0 => {Wa.Wasm.call(Nat.add(f, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call(Nat.add(f, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))):
  match f:
    case 0n:
      Empty.absurd(S.OR(
        S.EX(k0 => {Wa.Wasm.call(10n, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
        S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
          u.EXM(mm => S.EX(steps => {Wa.Wasm.call(10n, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
            Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case 1n:
      Empty.absurd(S.OR(
        S.EX(k0 => {Wa.Wasm.call(11n, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
        S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
          u.EXM(mm => S.EX(steps => {Wa.Wasm.call(11n, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
            Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case 2n+fp:
      +fr2 = {Wa.Wasm.Frame{u.alloc.after2(k), Nil{}, 1n, Nil{}, [len, 0, 4294967295, 0]} : Wa.Wasm.Frame}
      u.alloc.lock.s1(fp, k, len, p0, lim, gs, B0, rs, p2, lim2, gs2, B2, used,
        u.call.plus.inv(Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, PH.H.TS(), fr2, Wa.Wasm.Memory{p0, lim, [], B0})),
          rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))

def u.status.gs(zero: Bool, one: Bool, two: Bool, +p: U32, +lim: U32, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  {Wa.Wasm.run.status(zero, one, two, Wa.Wasm.Memory{p, lim, gs1, B}) ==
   Wa.Wasm.run.status(zero, one, two, Wa.Wasm.Memory{p, lim, gs2, B}) : Wa.Wasm.Outcome}:
  match zero one two:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def u.ran.gs(rs: List<&2, U32>, +X: Wa.Wasm.Module, +p: U32, +lim: U32, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +n1: Nat, +n2: Nat) ->
  {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p, lim, gs1, B}, n1}, X)) ==
   Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p, lim, gs2, B}, n2}, X)) : Wa.Wasm.Outcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{+s, _}:
      u.status.gs(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), p, lim, gs1, gs2, B)

def u.host.ran.done(+prog: Cr.Cir.Stmt, +regs: Nat, +f1: Nat, +k: U32, +a: U32, +len: U32, +p2: U32, +lim2: U32, +gs1: List<&2, Bool>, +B2: Wa.Wasm.Bytes,
  +X: Wa.Wasm.Module, +x: Wa.Wasm.Outcome, +rs: List<&2, U32>, +p3: U32, +lim3: U32, +gs3: List<&2, Bool>, +B3: Wa.Wasm.Bytes, +used: Nat,
  ex: {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p3, lim3, gs3, B3}, used}, X)) == x : Wa.Wasm.Outcome},
  lk: u.Lock(f1, Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), Nil{}, 1n, Nil{},
    List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}, p2, lim2, gs1, B2, rs, p3, lim3, B3, used, 1)) ->
  H.HO(x, gs1, Wa.Wasm.run.ran(Wa.Wasm.invoked(
    Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X))):
  match lk:
    case Inl{(+k1, ec)}:
      Inl{Equal.trans(Wa.Wasm.Outcome,
        Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X)),
        Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p3, lim3, S.Drop(k1, gs1), B3}, used}, X)), x,
        Equal.cong(Wa.Wasm.Call, Wa.Wasm.Outcome, z => Wa.Wasm.run.ran(Wa.Wasm.invoked(z, X)),
          Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}),
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p3, lim3, S.Drop(k1, gs1), B3}, used}, ec),
        Equal.trans(Wa.Wasm.Outcome,
          Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p3, lim3, S.Drop(k1, gs1), B3}, used}, X)),
          Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p3, lim3, gs3, B3}, used}, X)), x,
          u.ran.gs(rs, X, p3, lim3, S.Drop(k1, gs1), gs3, B3, used, used), ex))}
    case Inr{(+k1, (hg, (+mm, (+steps, ec))))}:
      Inr{(k1, (hg, Equal.cong(Wa.Wasm.Call, Wa.Wasm.Outcome, z => Wa.Wasm.run.ran(Wa.Wasm.invoked(z, X)),
        Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}),
        Wa.Wasm.Call.done{[1], mm, steps}, ec)))}

def u.host.ran.of(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  +f1: Nat, +k: U32, +a: U32, +len: U32, +p2: U32, +lim2: U32, +gs1: List<&2, Bool>, +B2: Wa.Wasm.Bytes,
  +X: Wa.Wasm.Module, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  c0: Wa.Wasm.Call,
  ec0: {Wa.Wasm.call(f1, PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, [], B2}) == c0 : Wa.Wasm.Call},
  ex: {Wa.Wasm.run.ran(Wa.Wasm.invoked(c0, X)) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs1, Wa.Wasm.run.ran(Wa.Wasm.invoked(
    Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X))):
  match c0:
    case Wa.Wasm.Call.trap{_}:
      Empty.absurd(H.HO(x, gs1, Wa.Wasm.run.ran(Wa.Wasm.invoked(
        Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X))),
        H.ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, ex))
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd(H.HO(x, gs1, Wa.Wasm.run.ran(Wa.Wasm.invoked(
        Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X))),
        H.ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z, ex))
    case Wa.Wasm.Call.done{+rs, Wa.Wasm.Memory{+p3, +lim3, +gs3, +B3}, +used}:
      +fr0 = {Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), Nil{}, 1n, Nil{},
        List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))} : Wa.Wasm.Frame}
      hinv = {({==}, ({==}, Inl{({==}, u.prog.top_ok(prog, regs, k, hgrow))})) : u.RunInv(fr0)}
      u.host.ran.done(prog, regs, f1, k, a, len, p2, lim2, gs1, B2, X, x, rs, p3, lim3, gs3, B3, used, ex,
        u.lockstep(True{}, f1, fr0, p2, lim2, gs1, B2, rs, p3, lim3, gs3, B3, used, hinv, ec0))

def u.host.written(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  ok: Bool, +f1: Nat, +k: U32, +a: U32, +len: U32, +p2: U32, +lim2: U32, +gs1: List<&2, Bool>, +B2: Wa.Wasm.Bytes,
  +cells: List<&2, Cr.Cir.Cell>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32},
  ex: {Wa.Wasm.run.written(ok, f1, Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p2, lim2, [], B2}}, a, len) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs1, Wa.Wasm.run.written(ok, Nat.add(f1, 10n), Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p2, lim2, gs1, B2}}, a, len)):
  match ok:
    case False{}:
      Inl{ex}
    case True{}:
      +X = Cr.Cir.module(prog, regs, cells)
      %Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), k, ek) :
        H.HO(x, gs1, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f1, 10n), PH.H.TS(), 1n, Cr.Cir.run(prog, regs, _), [a, len], Wa.Wasm.Memory{p2, lim2, gs1, B2}), X)))
      u.host.ran.of(prog, regs, hgrow, f1, k, a, len, p2, lim2, gs1, B2, X, x, hx,
        Wa.Wasm.call(f1, PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, [], B2}), {==},
        {(%ek : {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call(f1, PH.H.TS(), 1n, Cr.Cir.run(prog, regs, _), [a, len], Wa.Wasm.Memory{p2, lim2, [], B2}), X)) == x : Wa.Wasm.Outcome}; ex) :
          {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call(f1, PH.H.TS(), 1n, Cr.Cir.run(prog, regs, k), [a, len], Wa.Wasm.Memory{p2, lim2, [], B2}), X)) == x : Wa.Wasm.Outcome}})

def u.host.alloced.if(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  full: Bool, +f1: Nat, +k: U32, +a: U32, +len: U32, +p2: U32, +lim2: U32, +gs1: List<&2, Bool>, +B2: Wa.Wasm.Bytes,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32},
  ex: {Wa.Wasm.run.alloced.if(full, f1, Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p2, lim2, [], B2}}, a, len, i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs1, Wa.Wasm.run.alloced.if(full, Nat.add(f1, 10n), Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p2, lim2, gs1, B2}}, a, len, i)):
  match full:
    case True{}:
      Inl{ex}
    case False{}:
      u.host.written(prog, regs, hgrow, Wa.Wasm.fits(p2, a, len), f1, k, a, len, p2, lim2, gs1, Wa.Wasm.write.bytes(i, a, B2), cells, x, hx, ek, ex)

def u.mem.gs(m: Wa.Wasm.Memory) -> List<&2, Bool>:
  match m:
    case Wa.Wasm.Memory{_, _, g, _}:
      g

def u.step.gs(s: Wa.Wasm.Step) -> List<&2, Bool>:
  match s:
    case Wa.Wasm.Step.done{_, m}:
      u.mem.gs(m)
    case Wa.Wasm.Step.trap{m}:
      u.mem.gs(m)
    case Wa.Wasm.Step.next{_, m}:
      u.mem.gs(m)

def u.step.nil_gs.in(s0: Wa.Wasm.Step, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes, +k0: Nat,
  es0: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  hs0: u.SyncOf(s0, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), S.Drop(k0, []))) ->
  {u.step.gs(s0) == [] : List<&2, Bool>}:
  match s0:
    case Wa.Wasm.Step.done{+rs, Wa.Wasm.Memory{+p2, +lim2, +gs2, +B2}}:
      +eq = Equal.trans(Wa.Wasm.Step, Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}},
        Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, []), B2}},
        Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}}, es0), hs0)
      Equal.trans(List<&2, Bool>, gs2, S.Drop(k0, []), [],
        Equal.cong(Wa.Wasm.Step, List<&2, Bool>, z => u.step.gs(z),
          Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}}, Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, []), B2}}, eq),
        S.drop.nil(k0))
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{+p2, +lim2, +gs2, +B2}}:
      +eq = Equal.trans(Wa.Wasm.Step, Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs2, B2}},
        Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, S.Drop(k0, []), B2}},
        Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs2, B2}}, es0), hs0)
      Equal.trans(List<&2, Bool>, gs2, S.Drop(k0, []), [],
        Equal.cong(Wa.Wasm.Step, List<&2, Bool>, z => u.step.gs(z),
          Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs2, B2}}, Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, S.Drop(k0, []), B2}}, eq),
        S.drop.nil(k0))
    case Wa.Wasm.Step.next{_, Wa.Wasm.Memory{_, _, _, _}}:
      (egs, _) = hs0
      egs

def u.step.nil_gs.ok(+s0: Wa.Wasm.Step, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  sy: u.StepSync(fr, p, lim, [], B),
  +es0: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step}) ->
  {u.step.gs(s0) == [] : List<&2, Bool>}:
  match sy:
    case Inr{(_, (_, (_, (_, (_, (_, (_, (egr, _))))))))}:
      Empty.absurd({u.step.gs(s0) == [] : List<&2, Bool>}, N.true_ne_false(egr))
    case Inl{(+k0, hs)}:
      u.step.nil_gs.in(s0, fr, p, lim, B, k0, es0,
        {(%es0 : u.SyncOf(_, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), S.Drop(k0, [])); hs) :
          u.SyncOf(s0, Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), S.Drop(k0, []))})

def u.call.nil_gs.next(+fp: Nat, +fr1: Wa.Wasm.Frame, +p1: U32, +lim1: U32, +gs1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  hg0: {gs1 == [] : List<&2, Bool>},
  inv: S.EX(used1 => S.P2({Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, gs1, B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}, {1n+used1 == used : Nat})),
  ih: @+fr1a:Wa.Wasm.Frame -> @+p1a:U32 -> @+lim1a:U32 -> @+B1a:Wa.Wasm.Bytes -> @+used1:Nat ->
    {Wa.Wasm.call.go(fp, PH.H.TS(), fr1a, Wa.Wasm.Memory{p1a, lim1a, [], B1a}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call} ->
    {gs2 == [] : List<&2, Bool>}) -> {gs2 == [] : List<&2, Bool>}:
  (+used1, (ec0, _)) = inv
  ih(fr1, p1, lim1, B1, used1,
    {(%hg0 : {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, _, B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}; ec0) :
      {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call}})

def u.call.nil_gs.step(+fp: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  s0: Wa.Wasm.Step,
  es0: {Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  hg0: {u.step.gs(s0) == [] : List<&2, Bool>},
  ed: {Wa.Wasm.call.stepped(s0, g => m => Wa.Wasm.call.go(fp, PH.H.TS(), g, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call},
  ih: @+fr1:Wa.Wasm.Frame -> @+p1:U32 -> @+lim1:U32 -> @+B1:Wa.Wasm.Bytes -> @+used1:Nat ->
    {Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used1} : Wa.Wasm.Call} ->
    {gs2 == [] : List<&2, Bool>}) -> {gs2 == [] : List<&2, Bool>}:
  match s0:
    case Wa.Wasm.Step.done{+rs1, Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z),
        Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, lim1, gs1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, ed)
      Equal.trans(List<&2, Bool>, gs2, gs1, [],
        Equal.sym(List<&2, Bool>, gs1, gs2, Equal.cong(Wa.Wasm.Memory, List<&2, Bool>, z => u.mem.gs(z),
          Wa.Wasm.Memory{p1, lim1, gs1, B1}, Wa.Wasm.Memory{p2, lim2, gs2, B2}, em)), hg0)
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      Empty.absurd({gs2 == [] : List<&2, Bool>}, u.call.done.inj(Wa.Wasm.Call.trap{Wa.Wasm.Memory{p1, lim1, gs1, B1}}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case Wa.Wasm.Step.next{+fr1, Wa.Wasm.Memory{+p1, +lim1, +gs1, +B1}}:
      u.call.nil_gs.next(fp, fr1, p1, lim1, gs1, B1, rs, p2, lim2, gs2, B2, used, hg0,
        u.call.plus.inv(Wa.Wasm.call.go(fp, PH.H.TS(), fr1, Wa.Wasm.Memory{p1, lim1, gs1, B1}), rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed), ih)

def u.call.nil_gs(+f: Nat, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  ed: {Wa.Wasm.call.go(f, PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used} : Wa.Wasm.Call}) ->
  {gs2 == [] : List<&2, Bool>}:
  match f:
    case 0n:
      Empty.absurd({gs2 == [] : List<&2, Bool>}, u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used, ed))
    case 1n+fp:
      u.call.nil_gs.step(fp, fr, p, lim, B, rs, p2, lim2, gs2, B2, used,
        Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), {==},
        u.step.nil_gs.ok(Wa.Wasm.step(PH.H.TS(), fr, Wa.Wasm.Memory{p, lim, [], B}), fr, p, lim, B, u.step.sync(fr, p, lim, [], B), {==}),
        ed, fr1 => p1 => lim1 => B1 => used1 => ed1 => u.call.nil_gs(fp, fr1, p1, lim1, B1, rs, p2, lim2, gs2, B2, used1, ed1))

def u.host.alloced.rs(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  rs: List<&2, U32>, +f0: Nat, +k: U32, +len: U32, +gs: List<&2, Bool>, +k0: Nat,
  +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32}, hb: N.Le(used, f0), egs2: {gs2 == [] : List<&2, Bool>},
  ex: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, Cr.Cir.module(prog, regs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used},
    Cr.Cir.module(prog, regs, cells)), Nat.add(f0, 10n), len, i)):
  match rs:
    case Nil{}:
      Inl{ex}
    case Con{+a, _}:
      +X = Cr.Cir.module(prog, regs, cells)
      %MF.sub_add(f0, used, hb, 10n) :
        H.HO(x, gs, Wa.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), _, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}}, a, len, i))
      H.ho.drop(k0, gs, x, Wa.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.add(Nat.sub(f0, used), 10n), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}}, a, len, i),
        u.host.alloced.if(prog, regs, hgrow, U32.is_eq(a, 4294967295), Nat.sub(f0, used), k, a, len, p2, lim2, S.Drop(k0, gs), B2, cells, i, x, hx, ek,
          {(%egs2 : {Wa.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f0, used), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim2, _, B2}}, a, len, i) == x : Wa.Wasm.Outcome}; ex) :
            {Wa.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f0, used), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim2, [], B2}}, a, len, i) == x : Wa.Wasm.Outcome}}))

def u.host.alloced.done(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  +rs: List<&2, U32>, +f0: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +p2: U32, +lim2: U32, +gs2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +used: Nat,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32},
  hb: N.Le(used, f0),
  egs2: {gs2 == [] : List<&2, Bool>},
  lk: S.OR(
    S.EX(k0 => {Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used} : Wa.Wasm.Call}),
    S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
      u.EXM(mm => S.EX(steps => {Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}) ==
        Wa.Wasm.Call.done{[4294967295], mm, steps} : Wa.Wasm.Call}))))),
  ex: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, gs2, B2}, used}, Cr.Cir.module(prog, regs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
    Cr.Cir.module(prog, regs, cells)), Nat.add(f0, 10n), len, i)):
  match lk:
    case Inr{(+k0, (hg, (+mm, (+steps, ec))))}:
      +X = Cr.Cir.module(prog, regs, cells)
      Inr{(k0, (hg,
        (%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
            Wa.Wasm.Call.done{[4294967295], mm, steps}, ec) :
          {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), Nat.add(f0, 10n), len, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; {==})))}
    case Inl{(+k0, ec)}:
      +X = Cr.Cir.module(prog, regs, cells)
      %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim2, S.Drop(k0, gs), B2}, used}, ec) :
        H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), Nat.add(f0, 10n), len, i))
      u.host.alloced.rs(prog, regs, hgrow, rs, f0, k, len, gs, k0, p2, lim2, gs2, B2, used, cells, i, x, hx, ek, hb, egs2, ex)

def u.host.alloced.of(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  +f0: Nat, +k: U32, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32},
  c0: Wa.Wasm.Call,
  +ec0: {Wa.Wasm.call(f0, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, [], B0}) == c0 : Wa.Wasm.Call},
  +ex: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(c0, Cr.Cir.module(prog, regs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
    Cr.Cir.module(prog, regs, cells)), Nat.add(f0, 10n), len, i)):
  match c0:
    case Wa.Wasm.Call.trap{_}:
      Empty.absurd(H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
        Cr.Cir.module(prog, regs, cells)), Nat.add(f0, 10n), len, i)), H.ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, ex))
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd(H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
        Cr.Cir.module(prog, regs, cells)), Nat.add(f0, 10n), len, i)), H.ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z, ex))
    case Wa.Wasm.Call.done{+rs, Wa.Wasm.Memory{+p2, +lim2, +gs2, +B2}, +used}:
      +hb = {(%ec0 : MF.CB(f0, _); MF.call.bound(f0, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, [], B0})) : N.Le(used, f0)}
      +fr0 = {Wa.Wasm.Frame{M.body(Cr.Cir.alloc(k)), Nil{}, 1n, Nil{}, [len, 0, 0, 0]} : Wa.Wasm.Frame}
      +egs2 = u.call.nil_gs(f0, fr0, p0, lim, B0, rs, p2, lim2, gs2, B2, used, ec0)
      u.host.alloced.done(prog, regs, hgrow, rs, f0, k, len, p0, lim, gs, B0, p2, lim2, gs2, B2, used, cells, i, x, hx, ek, hb, egs2,
        u.alloc.lock(f0, k, len, p0, lim, gs, B0, rs, p2, lim2, gs2, B2, used, ec0), ex)

def u.host.sized(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  ln: Maybe<&2, U32>, +f0: Nat, +k: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +ek: {Cr.Wasm.encode.len(Cr.Cir.Cell, cells) == k : U32},
  +ex: {Wa.Wasm.run.sized(ln, f0, Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p0, lim, [], B0}}, i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.sized(ln, Nat.add(f0, 10n), Wa.Wasm.Instance{Cr.Cir.module(prog, regs, cells), Wa.Wasm.Memory{p0, lim, gs, B0}}, i)):
  match ln:
    case None{}:
      Inl{ex}
    case Some{+len}:
      +X = Cr.Cir.module(prog, regs, cells)
      %Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), k, ek) :
        H.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(f0, 10n), PH.H.TS(), 1n, Cr.Cir.alloc(_), [len], Wa.Wasm.Memory{p0, lim, gs, B0}), X), Nat.add(f0, 10n), len, i))
      u.host.alloced.of(prog, regs, hgrow, f0, k, len, p0, lim, gs, B0, cells, i, x, hx, ek,
        Wa.Wasm.call(f0, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, [], B0}), {==},
        {(%ek : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, PH.H.TS(), 1n, Cr.Cir.alloc(_), [len], Wa.Wasm.Memory{p0, lim, [], B0}), X), f0, len, i) == x : Wa.Wasm.Outcome}; ex) :
          {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, PH.H.TS(), 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, [], B0}), X), f0, len, i) == x : Wa.Wasm.Outcome}})

def u.host.init(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  ok: Bool, +f0: Nat, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +B0: Wa.Wasm.Bytes,
  +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  ex: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(ok, p0, lim, [], B0), Cr.Cir.module(prog, regs, cells)), i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(ok, p0, lim, gs, B0), Cr.Cir.module(prog, regs, cells)), i)):
  match ok:
    case False{}:
      Inl{ex}
    case True{}:
      +X = Cr.Cir.module(prog, regs, cells)
      %Equal.sym(Bool, Wa.Wasm.run.is_host(Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}), True{}, H.is.host(prog, regs, cells, Wa.Wasm.Memory{p0, lim, gs, B0})) :
        H.HO(x, gs, Wa.Wasm.run.instance(_, Nat.add(f0, 10n), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}, i))
      u.host.sized(prog, regs, hgrow, Wa.Wasm.length32(i), f0, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), p0, lim, gs, B0, cells, i, x, hx, {==},
        {(%H.is.host(prog, regs, cells, Wa.Wasm.Memory{p0, lim, [], B0}) :
          {Wa.Wasm.run.instance(_, f0, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, [], B0}}, i) == x : Wa.Wasm.Outcome}; ex) :
          {Wa.Wasm.run.sized(Wa.Wasm.length32(i), f0, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, [], B0}}, i) == x : Wa.Wasm.Outcome}})

def u.host.mem(+prog: Cr.Cir.Stmt, +regs: Nat, +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  b: Bool, +f0: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  ex: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), [], Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{20, Cr.Cir.bytes(cells)}}, Cr.Cir.module(prog, regs, cells)), i) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{20, Cr.Cir.bytes(cells)}}, Cr.Cir.module(prog, regs, cells)), i)):
  match b:
    case False{}:
      Inl{ex}
    case True{}:
      +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
      +lim = Wa.Wasm.min(m, 65536)
      +B0 = Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 20, Wa.Wasm.Bytes.zero{})
      u.host.init(prog, regs, hgrow, Wa.Wasm.fits.len(p0, 20, Wa.Wasm.length32(Cr.Cir.bytes(cells))), f0, p0, lim, gs, B0, cells, i, x, hx, ex)

def u.host.uniform(+prog: Cr.Cir.Stmt, +regs: Nat, +f0: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +x: Wa.Wasm.Outcome, +hx: H.is.ro(x),
  +hgrow: {u.grow_ok(0n, Cr.Cir.code.stmt(prog, 0n, [])) == True{} : Bool},
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +hok: {V.ok.stmt(prog, regs) == True{} : Bool},
  +hr: {Nat.is_le(6n+regs, U32.to_nat(50000)) == True{} : Bool},
  hs: N.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes([Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))])), U32.to_nat(4294967295)),
  e0: {Wa.Wasm.run(f0, Cr.Wasm.encode(Cr.Cir.module(prog, regs, cells)), i, Wa.Wasm.Engine{m, []}) == x : Wa.Wasm.Outcome}) ->
  H.HO(x, gs, Wa.Wasm.run(Nat.add(f0, 10n), Cr.Wasm.encode(Cr.Cir.module(prog, regs, cells)), i, Wa.Wasm.Engine{m, gs})):
  +X = Cr.Cir.module(prog, regs, cells)
  +w = Cr.Wasm.encode(X)
  +rd = M.round.sized(prog, regs, cells, 67108864, 4294967295, 50000, G.val_M2(), M.val_MAX(), {==},
    M.lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864), small), N.toLe(6n+regs, U32.to_nat(50000), hr), hs)
  +vd = V.valid.module(prog, regs, cells, hok, hr)
  +ex0 = Equal.trans(Wa.Wasm.Outcome,
    Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, []), i),
    Wa.Wasm.run(f0, w, i, Wa.Wasm.Engine{m, []}), x,
    Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(f0, w, i, Wa.Wasm.Engine{m, []}),
      Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, []), i), PH.H.run.eq(f0, w, i, m, [])), e0)
  +ex1 = {(%rd : {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(_, m, []), i) == x : Wa.Wasm.Outcome}; ex0) :
    {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Some{X}, m, []), i) == x : Wa.Wasm.Outcome}}
  +ex2 = {(%PH.H.inst.dec(X, m, []) : {Wa.Wasm.run.made(f0, _, i) == x : Wa.Wasm.Outcome}; ex1) :
    {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, []), i) == x : Wa.Wasm.Outcome}}
  +ex3 = {(%vd : {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(_, X, m, []), i) == x : Wa.Wasm.Outcome}; ex2) :
    {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, X, m, []), i) == x : Wa.Wasm.Outcome}}
  res = u.host.mem(prog, regs, hgrow, U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), f0, cells, i, m, gs, x, hx, ex3)
  rest = {(
    %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(w), Some{X}, rd) :
      H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.decoded(_, m, gs), i))
    %Equal.sym(Wa.Wasm.Made, Wa.Wasm.instantiate.decoded(Some{X}, m, gs), Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, gs), PH.H.inst.dec(X, m, gs)) :
      H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), _, i))
    %Equal.sym(Bool, Wa.Wasm.valid.module(X), True{}, vd) :
      H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.valid(_, X, m, gs), i))
    res) : H.HO(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i))}
  H.ho.rw(x, gs, Wa.Wasm.run.made(Nat.add(f0, 10n), Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i),
    Wa.Wasm.run(Nat.add(f0, 10n), w, i, Wa.Wasm.Engine{m, gs}), PH.H.run.eq(Nat.add(f0, 10n), w, i, m, gs), rest)

def mach_wasm.uniform.of(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: H.is.ro(x),
  q: &f:Nat -> H.HO(x, [], Wa.Wasm.run(f, Cr.Wasm.encode(Cr.Cir.module(Mc.Mach.code(), Mc.Mach.regs(), cells)), i, Wa.Wasm.Engine{m, []}))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs})):
  (+f0, p0) = q
  +e0 = H.ho.empty(x, Wa.Wasm.run(f0, Cr.Wasm.encode(Cr.Cir.module(Mc.Mach.code(), Mc.Mach.regs(), cells)), i, Wa.Wasm.Engine{m, []}), p0)
  (Nat.add(f0, 10n), gs =>
    (%module.of(Mc.Mach.code(), Mc.Mach.regs(), cells) : H.HO(x, gs, Wa.Wasm.run(Nat.add(f0, 10n), _, i, Wa.Wasm.Engine{m, gs}));
     u.host.uniform(Mc.Mach.code(), Mc.Mach.regs(), f0, cells, i, m, gs, x, hx, u.mach.grow_ok(), small, V.mach.ok(), {==}, CS.mach.size(cells), e0)))

def mach_wasm.uniform.go(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: H.is.ro(x),
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs})):
  mach_wasm.uniform.of(cells, i, m, x, small, hx, H.mach.all(n, cells, i, m, x, [], small, hx, e))

# the machine's module, on an engine of m pages, gives Cir's outcome x (a
# result or out of memory), or runs out of memory after a refusal, in one
# fuel for all of the engine's answers gs
def mach_wasm.uniform(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, hx: H.is.ro(x),
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs})):
  mach_wasm.uniform.go(n, cells, i, m, x, small, hx, e)

# the machine's module, on an engine of m pages, gives what Cir gives or
# runs out of memory (q): without the refusal's index
def mach_wasm.result.of(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  q: &f:Nat -> @+gs:List<&2, Bool> -> H.HO(Wa.Wasm.Outcome.result{o}, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, p) = q
  (f, gs => H.ho.or(Wa.Wasm.Outcome.result{o}, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), p(gs)))

# A: a result that Cir gives is one of the machine's module, or the module
# runs out of memory, in one fuel for each engine with the same pages
def mach_wasm.result(
  +n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  mach_wasm.result.of(cells, i, m, o, mach_wasm.uniform(n, cells, i, m, Wa.Wasm.Outcome.result{o}, small, Unit{}, e))

# the machine's module, on an engine that grants each grow, gives what Cir
# gives (q)
def mach_wasm.result.all.of(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  q: &f:Nat -> H.HO(Wa.Wasm.Outcome.result{o}, [], Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, []}))) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, p) = q
  (f, H.ho.empty(Wa.Wasm.Outcome.result{o}, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, []}), p))

# A: a result that Cir gives is one of the machine's module, on an engine
# that grants each grow within the pages
def mach_wasm.result.all(
  +n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  mach_wasm.result.all.of(cells, i, m, o, mach_wasm.host(n, cells, i, m, Wa.Wasm.Outcome.result{o}, [], small, Unit{}, e))

# the machine's module, on an engine of m pages, runs out of memory when Cir
# does (q)
def mach_wasm.oom.of(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  q: &f:Nat -> @+gs:List<&2, Bool> -> H.HO(Wa.Wasm.Outcome.out_of_memory{}, gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+f, p) = q
  (f, gs => H.ho.oom(gs, Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}), p(gs)))

# A: when Cir runs out of memory, so does the machine's module, in one fuel
# for each engine with the same pages
def mach_wasm.oom(
  +n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result(n, Mc.Mach.code(), Mc.Mach.regs(), cells, i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  mach_wasm.oom.of(cells, i, m, mach_wasm.uniform(n, cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, small, Unit{}, e))

# A: a module that halts at once with a status other than 0 gives no result,
# on any engine
def halt.no_result(
  +f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> Empty:
  PH.halt.no_result.proof(f, s, i, eng, o, ns, e)

# A: a module that halts at once with the status 1 runs out of memory, in
# one fuel for each engine with the same pages
def halt.oom(+i: List<&2, Word(8n)>, +m: U32) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  PH.halt.oom.proof(i, m)

# A: a module that halts at once with a status other than 0 is in the
# subset, on any engine
def halt.in_subset(
  +f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}
) -> Empty:
  PH.halt.in_subset.proof(f, s, i, eng, ns, e)
