# roles: the calls that a run has itself
# ======================================
#
# A call that a helper gets stands for one that the run has itself (Claim.real). FACT: a call that the run has is never one of the wrong ones
# of Works.wrong. FACT stands.of: the claim, as data.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../../../Wasm/tuning.bend as Tune
import ./role_fine.bend as Rf
import ./never.bend as Nv
import ./state.bend as Sa
import ./steps.bend as Sp

# Kinds
# -----

def kind.pick(b: Bool, +x: Fl.Val, +h: {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) == True{} : Bool}) -> {Bool.or(Fl.Val.is_term(Bool.pick(Fl.Val, b, x, Fl.Val.opq{})), Sa.Val.is_list(Bool.pick(Fl.Val, b, x, Fl.Val.opq{}))) == True{} : Bool}:
  match b:
    case True{}: h
    case False{}: {==}

def kind.hole(b: Bool, +x: Fl.Val, +h: {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) == True{} : Bool}) -> {Bool.or(Fl.Val.is_term(Bool.pick(Fl.Val, b, Fl.Val.opq{}, x)), Sa.Val.is_list(Bool.pick(Fl.Val, b, Fl.Val.opq{}, x))) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: h

def kinds.values(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +p: Pa.Place, +i: Nat, h: Ss.T(Sa.Levels.are_kinds(vs))) -> Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, vs, i))):
  match vs h:
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+x, +rest} +h1:
      +a = {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) : Bool}
      +b = {Pa.Place.needs(k, bs, p, i) : Bool}
      +y = {Bool.pick(Fl.Val, b, x, Fl.Val.opq{}) : Fl.Val}
      K.and.i(Bool.or(Fl.Val.is_term(y), Sa.Val.is_list(y)), Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, rest, 1n+i)), kind.pick(b, x, K.and.l(a, Sa.Levels.are_kinds(rest), h1)), kinds.values(rest, k, bs, p, 1n+i, K.and.r(a, Sa.Levels.are_kinds(rest), h1)))
    case Fl.Val.lab{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.lab{x0}, i))), h1)
    case Fl.Val.rfl{} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.rfl{}, i))), h1)
    case Fl.Val.opq{} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.opq{}, i))), h1)
    case Fl.Val.tup{+x0, +x1, +x2} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.tup{x0, x1, x2}, i))), h1)
    case Fl.Val.ctor{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.ctor{x0, x1}, i))), h1)
    case Fl.Val.nat{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.nat{x0}, i))), h1)
    case Fl.Val.u32{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.u32{x0}, i))), h1)
    case Fl.Val.word{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.word{x0, x1}, i))), h1)
    case Fl.Val.odd{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.odd{x0}, i))), h1)
    case Fl.Val.fun{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.fun{x0, x1}, i))), h1)
    case Fl.Val.exp{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, p, Fl.Val.exp{x0, x1}, i))), h1)

def kinds.left(vs: Fl.Val, +hs: Nc.Holes(), +i: Nat, h: Ss.T(Sa.Levels.are_kinds(vs))) -> Ss.T(Sa.Levels.are_kinds(Ro.Values.left(vs, hs, i))):
  match vs h:
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+x, +rest} +h1:
      +a = {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) : Bool}
      +b = {Nc.Holes.has(hs, i) : Bool}
      +y = {Bool.pick(Fl.Val, b, Fl.Val.opq{}, x) : Fl.Val}
      K.and.i(Bool.or(Fl.Val.is_term(y), Sa.Val.is_list(y)), Sa.Levels.are_kinds(Ro.Values.left(rest, hs, 1n+i)), kind.hole(b, x, K.and.l(a, Sa.Levels.are_kinds(rest), h1)), kinds.left(rest, hs, 1n+i, K.and.r(a, Sa.Levels.are_kinds(rest), h1)))
    case Fl.Val.lab{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.lab{x0}, hs, i))), h1)
    case Fl.Val.rfl{} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.rfl{}, hs, i))), h1)
    case Fl.Val.opq{} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.opq{}, hs, i))), h1)
    case Fl.Val.tup{+x0, +x1, +x2} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.tup{x0, x1, x2}, hs, i))), h1)
    case Fl.Val.ctor{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.ctor{x0, x1}, hs, i))), h1)
    case Fl.Val.nat{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.nat{x0}, hs, i))), h1)
    case Fl.Val.u32{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.u32{x0}, hs, i))), h1)
    case Fl.Val.word{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.word{x0, x1}, hs, i))), h1)
    case Fl.Val.odd{+x0} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.odd{x0}, hs, i))), h1)
    case Fl.Val.fun{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.fun{x0, x1}, hs, i))), h1)
    case Fl.Val.exp{+x0, +x1} h1: K.ff(Ss.T(Sa.Levels.are_kinds(Ro.Values.left(Fl.Val.exp{x0, x1}, hs, i))), h1)

def Offer.vals(o: Pa.Offer) -> Fl.Val:
  match o:
    case Pa.Offer{_, vs, _}: vs

def Place.vals(x: Pa.Place) -> Fl.Val:
  match x:
    case Pa.Place{Fl.Frame{_, vs}, _}: vs

# FACT: the levels of a call that a run has are kinds
def kinds.offer(+k: Nat, +bs: List<&2, Fl.Block>, x: Pa.Place, +u: Pa.Offer, b: Maybe<&2, Nc.Beside>, +e: {Pa.Offer.if(b, Pa.Offer.make(k, bs, x)) == Some{u} : Maybe<&2, Pa.Offer>}, h: Ss.T(Sa.Levels.are_kinds(Place.vals(x)))) -> Ss.T(Sa.Levels.are_kinds(Offer.vals(u))):
  match x b e h:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs} Some{_} +e1 +h1:
      +m = {Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}) : Pa.Offer}
      %K.some.inj(Pa.Offer, m, u, e1) : Ss.T(Sa.Levels.are_kinds(Offer.vals(_)))
      kinds.values(vs, k, bs, Pa.Place{Fl.Frame{f, vs}, hs}, 1n, h1)
    case Pa.Place{Fl.Frame{+f, +vs}, +hs} None{} +e1 _: K.none.some(Pa.Offer, Ss.T(Sa.Levels.are_kinds(Offer.vals(u))), u, e1)

# Places
# ------

def bind.inv(m: Maybe<&2, Pa.Place>, +k: Nat, +bs: List<&2, Fl.Block>, +u: Pa.Offer, e: {Maybe.bind(&2, Pa.Place, Pa.Offer, m, x => Pa.Place.offer(k, bs, x)) == Some{u} : Maybe<&2, Pa.Offer>}) -> Hp.Ex(Pa.Place, x => Gc.And({m == Some{x} : Maybe<&2, Pa.Place>}, {Pa.Place.offer(k, bs, x) == Some{u} : Maybe<&2, Pa.Offer>})):
  match m e:
    case Some{+x} e1: (x, ({==}, e1))
    case None{} e1: K.none.some(Pa.Offer, Hp.Ex(Pa.Place, x => Gc.And({None{} == Some{x} : Maybe<&2, Pa.Place>}, {Pa.Place.offer(k, bs, x) == Some{u} : Maybe<&2, Pa.Offer>})), u, e1)

def bind.to(+m: Maybe<&2, Pa.Place>, +k: Nat, +bs: List<&2, Fl.Block>, +u: Pa.Offer, +x: Pa.Place, +e: {m == Some{x} : Maybe<&2, Pa.Place>}, h: {Pa.Place.offer(k, bs, x) == Some{u} : Maybe<&2, Pa.Offer>}) -> {Maybe.bind(&2, Pa.Place, Pa.Offer, m, x => Pa.Place.offer(k, bs, x)) == Some{u} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, Pa.Place>, m, Some{x}, e) : {Maybe.bind(&2, Pa.Place, Pa.Offer, _, x => Pa.Place.offer(k, bs, x)) == Some{u} : Maybe<&2, Pa.Offer>}
  h

def has.needed(+bs: List<&2, Fl.Block>, x: Pa.Place, +k: Nat, u: Pa.Offer, e: {Pa.Place.offer(k, bs, x) == Some{u} : Maybe<&2, Pa.Offer>}) -> Sa.Place.has(bs, x, k, u):
  match x u e:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs} Pa.Offer{+g, +us, +hs} e1: Inl{e1}

# FACT: a call that stands there is one that the run has
def real.of(+q: Fs.Prog, +i: T.Bytes(), +rs: Nv.Bs(), +path: Pa.Path, x: Pa.Place, +k: Nat, u: Pa.Offer, +e: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{x} : Maybe<&2, Pa.Place>}, h: Sa.Place.has(Fs.Prog.blocks(q), x, k, u)) -> Nv.Real(q, i, rs, u):
  match x u e h:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs} Pa.Offer{+g, +us, +hs} +e1 Inl{+a}: Inl{(path, (k, bind.to(Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), k, Fs.Prog.blocks(q), Pa.Offer{g, us, hs}, Pa.Place{Fl.Frame{f, vs}, gs}, e1, a)))}
    case Pa.Place{Fl.Frame{+f, +vs}, +gs} Pa.Offer{+g, +us, +hs} +e1 Inr{Tuple{Tuple{+ef, +ih}, Tuple{+eu, +st}}}:
      Inr{(path, (vs, (gs, (k, ((%ef : {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{_, vs}, gs}} : Maybe<&2, Pa.Place>}; e1), (ih, (eu,
        (%ef : {Ro.Step.sticks(k, Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), Fl.Val.opq{}, [Fl.Frame{_, vs}]), hs) == True{} : Bool}; st))))))))}

# The claim
# ---------

def level.of(+x: Fl.Val, +y: Fl.Val, h: Ro.Level.is_like(x, y)) -> Sa.Level.same(x, y):
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{e}

def levels.of(vs: Fl.Val, us: Fl.Val, h: Ro.Levels.are_like(vs, us)) -> Sa.Levels.same(vs, us):
  match vs us h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{a, b}: (level.of(x, y, a), levels.of(xs, ys, b))
    case Fl.Val.nil{} Fl.Val.nil{} _: Unit{}
    case Fl.Val.lab{+x0} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.lab{x0}, us1), h1)
    case Fl.Val.rfl{} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.rfl{}, us1), h1)
    case Fl.Val.opq{} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.opq{}, us1), h1)
    case Fl.Val.tup{+x0, +x1, +x2} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.tup{x0, x1, x2}, us1), h1)
    case Fl.Val.ctor{+x0, +x1} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.ctor{x0, x1}, us1), h1)
    case Fl.Val.nat{+x0} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.nat{x0}, us1), h1)
    case Fl.Val.u32{+x0} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.u32{x0}, us1), h1)
    case Fl.Val.word{+x0, +x1} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.word{x0, x1}, us1), h1)
    case Fl.Val.odd{+x0} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.odd{x0}, us1), h1)
    case Fl.Val.fun{+x0, +x1} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.fun{x0, x1}, us1), h1)
    case Fl.Val.exp{+x0, +x1} +us1 h1: Empty.absurd(Sa.Levels.same(Fl.Val.exp{x0, x1}, us1), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.lab{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.lab{x0}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.rfl{} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.rfl{}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.opq{} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.opq{}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.tup{+x0, +x1, +x2} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.tup{x0, x1, x2}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.ctor{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.ctor{x0, x1}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.nat{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.nat{x0}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.u32{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.u32{x0}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.word{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.word{x0, x1}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.odd{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.odd{x0}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.fun{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.fun{x0, x1}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.exp{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.exp{x0, x1}), h1)
    case Fl.Val.con{+y, +ys} Fl.Val.nil{} h1: Empty.absurd(Sa.Levels.same(Fl.Val.con{y, ys}, Fl.Val.nil{}), h1)
    case Fl.Val.nil{} Fl.Val.lab{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.lab{x0}), h1)
    case Fl.Val.nil{} Fl.Val.rfl{} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.rfl{}), h1)
    case Fl.Val.nil{} Fl.Val.opq{} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.opq{}), h1)
    case Fl.Val.nil{} Fl.Val.tup{+x0, +x1, +x2} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.tup{x0, x1, x2}), h1)
    case Fl.Val.nil{} Fl.Val.ctor{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.ctor{x0, x1}), h1)
    case Fl.Val.nil{} Fl.Val.nat{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.nat{x0}), h1)
    case Fl.Val.nil{} Fl.Val.u32{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.u32{x0}), h1)
    case Fl.Val.nil{} Fl.Val.word{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.word{x0, x1}), h1)
    case Fl.Val.nil{} Fl.Val.odd{+x0} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.odd{x0}), h1)
    case Fl.Val.nil{} Fl.Val.fun{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.fun{x0, x1}), h1)
    case Fl.Val.nil{} Fl.Val.exp{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.exp{x0, x1}), h1)
    case Fl.Val.nil{} Fl.Val.con{+x0, +x1} h1: Empty.absurd(Sa.Levels.same(Fl.Val.nil{}, Fl.Val.con{x0, x1}), h1)

def offer.of(o: Pa.Offer, u: Pa.Offer, h: Ro.Offer.is_like(o, u)) -> Sa.Offer.same(o, u):
  match o u h:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+g, +us, +ks} Tuple{a, Tuple{b, c}}: (a, (b, levels.of(vs, us, c)))

# some call of the run stands for o
def Stands(+run: Ro.Run, +o: Pa.Offer) -> Data:
  Hp.Ex(Pa.Offer, u => Sa.Offer.stands(run, o, u))

def needed.of(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +o: Pa.Offer, +path: Pa.Path, +k: Nat, +u: Pa.Offer, +l: Sa.Offer.same(o, u),
  h: Hp.Ex(Pa.Place, x => Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{x} : Maybe<&2, Pa.Place>}, {Pa.Place.offer(k, Fs.Prog.blocks(q), x) == Some{u} : Maybe<&2, Pa.Offer>}))) -> Stands(Ro.Run{q, p, i, rs}, o):
  (+x, (+e, +a)) = h
  (u, (path, (x, (k, (e, (has.needed(Fs.Prog.blocks(q), x, k, u, a), l))))))

# FACT: a claim that is right says it
def stands.of(run: Ro.Run, o: Pa.Offer, h: Ro.Offer.is_real(run, o)) -> Stands(run, o):
  match run o h:
    case Ro.Run{+q, +p, +i, +rs} +o1 Inl{Tuple{+path, Tuple{+k, Tuple{+u, Tuple{Tuple{_, Tuple{_, +e}}, l}}}}}:
      needed.of(q, p, i, rs, o1, path, k, u, offer.of(o1, u, l), bind.inv(Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), k, Fs.Prog.blocks(q), u, e))
    case Ro.Run{+q, +p, +i, +rs} Pa.Offer{+f, +us, +hs} Inr{Tuple{+path, Tuple{+vs, Tuple{+gs, Tuple{+k, Tuple{+e, Tuple{+ih, Tuple{l, +st}}}}}}}}:
      +ws = {Ro.Values.left(vs, hs, 1n) : Fl.Val}
      (Pa.Offer{f, ws, hs}, (path, (Pa.Place{Fl.Frame{f, vs}, gs}, (k, (e, (Inr{(({==}, ih), ({==}, st))}, ({==}, ({==}, levels.of(us, ws, l)))))))))

# FACT: a call that stands for o is one that the run has
def stands.real(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +o: Pa.Offer, +u: Pa.Offer, h: Sa.Offer.stands(Ro.Run{q, p, i, rs}, o, u)) -> Gc.And(Nv.Real(q, i, rs, u), Sa.Offer.same(o, u)):
  (+path, (+x, (+k, (+e, (a, l))))) = h
  (real.of(q, i, rs, path, x, k, u, e, a), l)

# and o can stand for it
def stands.like(run: Ro.Run, +o: Pa.Offer, +u: Pa.Offer, h: Sa.Offer.stands(run, o, u)) -> Sa.Offer.same(o, u):
  match run h:
    case Ro.Run{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, l}}}}}: l

# Never wrong
# -----------

def Bs(~limits: Cfg.Limits, +q: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))

# the two halves of Kinds.law
def Kinds.frame(~limits: Cfg.Limits) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}) ->
    @+path: Pa.Path -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+gs: Nc.Holes() -> {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>} -> Ss.T(Sa.Levels.are_kinds(vs))

def Kinds.value(~limits: Cfg.Limits) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}) ->
    @+u: Pa.Offer -> Nv.Real(q, i, rs, u) -> @+g: Nt.Fn -> Nv.Is.cut(q, g, u) -> @+m: Nat -> @+v: Fl.Val ->
    {Nv.Helper.at(~limits, q, g, u, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step} -> Ss.T(Fl.Val.is_term(v))

# the helper of q at u is one of the wrong ones
def Wrong(~limits: Cfg.Limits, +q: Fs.Prog, +u: Pa.Offer) -> Data:
  Gc.Alt(Sa.Job.wrong(Nv.Prog.cuts(q), Bs(~limits, q), u), Gc.Alt(Sa.Job.loose(Nv.Prog.cuts(q), Bs(~limits, q), u), Sa.Offer.mixed(u)))

def needed.kinds(~limits: Cfg.Limits, first: Kinds.frame(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +u: Pa.Offer, +path: Pa.Path, +k: Nat,
  h: Hp.Ex(Pa.Place, x => Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{x} : Maybe<&2, Pa.Place>}, {Pa.Place.offer(k, Fs.Prog.blocks(q), x) == Some{u} : Maybe<&2, Pa.Offer>}))) -> Ss.T(Sa.Levels.are_kinds(Offer.vals(u))):
  match h:
    case Tuple{Pa.Place{Fl.Frame{+f, +vs}, +gs}, Tuple{+e, +a}}:
      +x = {Pa.Place{Fl.Frame{f, vs}, gs} : Pa.Place}
      kinds.offer(k, Fs.Prog.blocks(q), x, u, Pa.Place.beside(k, Fs.Prog.blocks(q), x), a, first(q, p, i, rs, good, path, f, vs, gs, e))

# the levels of the frame of a call that the run has
def real.kinds(~limits: Cfg.Limits, first: Kinds.frame(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +u: Pa.Offer, r: Nv.Real(q, i, rs, u)) -> Ss.T(Sa.Levels.are_kinds(Offer.vals(u))):
  match u r:
    case +u1 Inl{Tuple{+path, Tuple{+k, +e}}}: needed.kinds(~limits, first, q, p, i, rs, good, u1, path, k, bind.inv(Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), k, Fs.Prog.blocks(q), u1, e))
    case Pa.Offer{+f, +us, +hs} Inr{Tuple{+path, Tuple{+vs, Tuple{+gs, Tuple{+k, Tuple{+e, Tuple{_, Tuple{+eu, _}}}}}}}}:
      %Equal.sym(Fl.Val, us, Ro.Values.left(vs, hs, 1n), eu) : Ss.T(Sa.Levels.are_kinds(_))
      kinds.left(vs, hs, 1n, first(q, p, i, rs, good, path, f, vs, gs, e))

# never.bend, for a run that is good
def never(~limits: Cfg.Limits, nv: Nv.Never(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +u: Pa.Offer, +r: Nv.Real(q, i, rs, u), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat, e: {Nv.Helper.at(~limits, q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match good:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+read, Tuple{+ok, Tuple{+eq, Tuple{+fine, +apart}}}}}}}: nv(n, ds, hs, q, p, read, ok, eq, apart, fine, i, rs, u, r, g, cut, m, e)

def fine.with(~limits: Cfg.Limits, nv: Nv.Never(~limits), first: Kinds.frame(~limits), second: Kinds.value(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), u: Pa.Offer, +r: Nv.Real(q, i, rs, u), h: Wrong(~limits, q, u)) -> Empty:
  match u r h:
    case Pa.Offer{+f, +us, +hs} +r1 Inl{Tuple{+g, Tuple{+n, Tuple{+has, e}}}}: never(~limits, nv, q, p, i, rs, good, Pa.Offer{f, us, hs}, r1, g, has, n, e)
    case Pa.Offer{+f, +us, +hs} +r1 Inr{Inl{Tuple{+n, Tuple{+v, Tuple{Tuple{+g, Tuple{+has, +e}}, +no}}}}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Fl.Val.is_term(v), False{}, Equal.sym(Bool, Fl.Val.is_term(v), True{}, second(q, p, i, rs, good, Pa.Offer{f, us, hs}, r1, g, has, n, v, e)), no))
    case Pa.Offer{+f, +us, +hs} +r1 Inr{Inr{+no}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Sa.Levels.are_kinds(us), False{}, Equal.sym(Bool, Sa.Levels.are_kinds(us), True{}, real.kinds(~limits, first, q, p, i, rs, good, Pa.Offer{f, us, hs}, r1)), no))

# FACT: a call that the run has is none of the wrong ones
def fine(~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +u: Pa.Offer, +r: Nv.Real(q, i, rs, u), h: Wrong(~limits, q, u)) -> Empty:
  (first, second) = kd
  fine.with(~limits, nv, first, second, q, p, i, rs, good, u, r, h)

# In the memory of the WASM target
# --------------------------------

def Wasm.fine(nv: Nv.Never(~Tune.limits()), kd: Sp.Kinds.law(~Tune.limits()), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), +u: Pa.Offer, +r: Nv.Real(q, i, rs, u), h: Wrong(~Tune.limits(), q, u)) -> Empty:
  fine(~Tune.limits(), nv, kd, q, p, i, rs, good, u, r, h)
