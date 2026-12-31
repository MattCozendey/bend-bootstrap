# Wasm: the proof of its law
# ==========================
#
# laws.bend speaks of each part of an engine. Here is the same for whole engines.

import Base
import ../../shared/outcome.bend as Oc
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../Model/impl.bend as Wa
import ../../../Compiler/Naive/proofs/kit.bend as K
import ../../shared/proofs/build.bend as Sbu
import ../Build/impl.bend as Bui
import ../spec.bend as R
import ./modules.bend as Mo
import ./laws.bend as L
import ../../../Shared/proofs/nums.bend as Nu

def limit(-o: Oc.Outcome, +tr: Sn.Session.Trace, h: Mo.Outcomes(o, tr)) -> Either<{o == T.Outcome.of(tr) : Oc.Outcome}, {R.Outcome.is_limit(o) == True{} : Bool}>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Equal.cong(Oc.Outcome, Bool, u => R.Outcome.is_limit(u), o, Oc.Outcome.out_of_memory{}, e)}
    case Inr{Inr{Inl{e}}}:
      Inr{Equal.cong(Oc.Outcome, Bool, u => R.Outcome.is_limit(u), o, Oc.Outcome.out_of_stack{}, e)}
    case Inr{Inr{Inr{e}}}:
      Inr{Equal.cong(Oc.Outcome, Bool, u => R.Outcome.is_limit(u), o, Oc.Outcome.refused{}, e)}

def fine.at(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(Nu.n64()), +f: Nat, g: @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr), d: Wa.Wasm.Engine,
  e: {R.Engine.pages(d) == m : Word(Nu.n64())}) -> Either<{Wa.Wasm.run_session(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {R.Outcome.is_limit(Wa.Wasm.run_session(f, w, i, rs, d)) == True{} : Bool}>:
  match d:
    case Wa.Wasm.Engine{+k, +gs, +a, +cs, +x}:
      %Equal.sym(Word(Nu.n64()), k, m, e) : Either<{Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{_, gs, a, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}, {R.Outcome.is_limit(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{_, gs, a, cs, x})) == True{} : Bool}>
      limit(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, g(gs, a, cs, x))

def fine.to(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(Nu.n64()), h: Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>) ->
  Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {R.Engine.pages(d) == m : Word(Nu.n64())} -> Either<{Wa.Wasm.run_session(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {R.Outcome.is_limit(Wa.Wasm.run_session(f, w, i, rs, d)) == True{} : Bool}>>:
  (+f, g) = h
  (f, +d => e => fine.at(w, i, rs, tr, m, f, g, d, e))

def holds.open(gs: List<&2, Bool>, a: Bool, +cs: List<&2, Nat>, +x: List<&2, Bool>, +w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(Nu.n64()), +f: Nat,
  g: @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome},
  o: {R.Engine.is_open.of(gs, a, cs) == True{} : Bool}) -> {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}:
  match gs a:
    case Nil{} True{}:
      g(cs, o, x)
    case Nil{} False{}:
      K.ff({Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, False{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}, o)
    case Con{+b, +r} +a0:
      K.ff({Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Con{b, r}, a0, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}, o)

def holds.at(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(Nu.n64()), +f: Nat, g: @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}, d: Wa.Wasm.Engine,
  e: {R.Engine.pages(d) == m : Word(Nu.n64())}, o: {R.Engine.is_open(d) == True{} : Bool}) -> {Wa.Wasm.run_session(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}:
  match d:
    case Wa.Wasm.Engine{+k, +gs, +a, +cs, +x}:
      %Equal.sym(Word(Nu.n64()), k, m, e) : {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{_, gs, a, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}
      holds.open(gs, a, cs, x, w, i, rs, tr, m, f, g, o)

def holds.to(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(Nu.n64()), h: Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+d: Wa.Wasm.Engine -> {R.Engine.pages(d) == m : Word(Nu.n64())} -> {R.Engine.is_open(d) == True{} : Bool} -> {Wa.Wasm.run_session(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +d => e => o => holds.at(w, i, rs, tr, m, f, g, d, e, o))

def R.right(n, p):
  (+f => +i => +rs => +d => +tr => e => L.right(n, p, f, i, rs, d, tr, e),
    (+i => +rs => +ns => +tr => +m => e => fine.to(Bui.Bytes.build(n, p), i, rs, tr, m, L.fine(n, p, i, rs, ns, tr, m, e)),
      (+i => +rs => +ns => +tr => +m => e => big => holds.to(Bui.Bytes.build(n, p), i, rs, tr, m, L.holds(n, p, i, rs, ns, tr, m, Sbu.gives.is(p, i, rs, ns, Some{tr}, e), L.big.is(p, i, rs, ns, m, big))),
        +f => +i => +rs => +d => L.inside(n, p, f, i, rs, d))))
