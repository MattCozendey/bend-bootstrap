# Ends.law of steps.bend: each call that a session with a trace needs ends in a helper
# ====================================================================================
#
# u: an offer of a place of the run. The place is good (ends_place.bend), so the program comes to the call of u and goes on after it to an end, and the helper of u ends
# (ends_role.bend). A frame that gets stuck before its call is no place of a session with a trace, since the program is stuck there too. One number of steps is enough
# for both laws of steps.bend about the end: Ends.law and Turns.law.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../cut.bend as Cu
import ../../../../Session/impl.bend as Sn
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/cover.bend as Co
import ../../../../Compiler/Native/proofs/steps.bend as Ns
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/proofs/partner.bend as Pp
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ../../../../Compiler/proofs/core.bend as Co2
import ../../../../Compiler/Naive/turns.bend as Nu
import ./code_size.bend as Z
import ./cut_ok.bend as Ck
import ./cut_real.bend as Cr
import ./ends_place.bend as E
import ./ends_role.bend as Er
import ./never.bend as Nv
import ./steps.bend as St
import ./steps_bound.bend as Sb
import ./stick_same.bend as Si
import ./turns_flow.bend as F
import ./turns_gives.bend as G
import ./turns_law.bend as Tl
import ./value_flow.bend as Vf

def MO() -> Data:
  Maybe<&2, Pa.Offer>

# what the helper gets for the value that the frame waits for
def Nothing() -> Fl.Val:
  Fl.Val.nullary(Pg.Program.name.nil())

# Values with another first one
# -----------------------------

def head.at(i: Nat, +hs: Nc.Holes(), +a: Fl.Val, +x: Fl.Val, +vs: Fl.Val, +u: Fl.Val, +z: A.T(Nc.Holes.has(hs, 0n)), +s: A.Same(hs, Fl.Val.con{a, vs}, u), +g: A.F(Nc.Holes.has(hs, i))) -> {Fl.Val.at(Fl.Val.con{x, vs}, i) == Fl.Val.at(u, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Some{x} == Fl.Val.at(u, 0n) : A.MV()}, Equal.trans(Bool, True{}, Nc.Holes.has(hs, 0n), False{}, Equal.sym(Bool, Nc.Holes.has(hs, 0n), True{}, z), g))
    case 1n+(+d):
      A.same.at(hs, Fl.Val.con{a, vs}, u, 1n+d, s, g)

# 0 is a hole, so any value can be there
def head.new(+hs: Nc.Holes(), +a: Fl.Val, +x: Fl.Val, +vs: Fl.Val, +u: Fl.Val, +z: A.T(Nc.Holes.has(hs, 0n)), +s: A.Same(hs, Fl.Val.con{a, vs}, u)) -> A.Same(hs, Fl.Val.con{x, vs}, u):
  A.same.of(hs, Fl.Val.con{x, vs}, u, (A.same.length(hs, Fl.Val.con{a, vs}, u, s), +i => g => head.at(i, hs, a, x, vs, u, z, s, g)))

def Is.term(+e: Fl.Val, +j: Nat) -> Bool:
  Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(e, j), Fl.Val.opq{}))

def term.new(j: Nat, +a: Fl.Val, +x: Fl.Val, +vs: Fl.Val, +t: A.T(Fl.Val.is_term(x)), h: A.T(Is.term(Fl.Val.con{a, vs}, j))) -> A.T(Is.term(Fl.Val.con{x, vs}, j)):
  match j:
    case 0n:
      t
    case 1n+(+d):
      h

def terms.new(c: Nc.Holes(), +a: Fl.Val, +x: Fl.Val, +vs: Fl.Val, +t: A.T(Fl.Val.is_term(x)), +h: A.T(Nc.Holes.are_terms(c, Fl.Val.con{a, vs}))) -> A.T(Nc.Holes.are_terms(c, Fl.Val.con{x, vs})):
  match c:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Is.term(Fl.Val.con{x, vs}, j), Nc.Holes.are_terms(rest, Fl.Val.con{x, vs}), term.new(j, a, x, vs, t, K.and.l(Is.term(Fl.Val.con{a, vs}, j), Nc.Holes.are_terms(rest, Fl.Val.con{a, vs}), h)),
        terms.new(rest, a, x, vs, t, K.and.r(Is.term(Fl.Val.con{a, vs}, j), Nc.Holes.are_terms(rest, Fl.Val.con{a, vs}), h)))

# The call of an offer
# --------------------

# the run beside of the frame f with the values us finds c, and the program comes to c
def Met(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +us: Fl.Val, +k: Nat, +gs: Nc.Holes()) -> Data:
  A.Ex(Nc.Beside, c => K.P2({Nc.Frame.beside(k, Js.Raw(q), gs, Fl.Frame{f, us}, Nothing()) == Some{c} : Wa.MB()}, Er.Comes(b, Js.Raw(q), Er.Room(~limits, q), c)))

def room(~limits: Cfg.Limits, +q: Fs.Prog) -> Z.Whole(Js.Raw(q), Er.Room(~limits, q)):
  K.le.add(Z.Blocks.size(Js.Raw(q)), Nat.add(Z.Blocks.size(Js.Mid(~limits, q)), Z.Blocks.size(Js.New(~limits, q))))

def met.of(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +us: Fl.Val, +k: Nat, +gs: Nc.Holes(), +c: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), gs, Fl.Frame{f, us}, Nothing()) == Some{c} : Wa.MB()},
  +ws: Fl.Val, +x: Fl.Val, +fs: Z.Fs(), +s: A.Same(gs, Fl.Val.con{Nothing(), us}, Fl.Val.con{x, ws}), +en: E.Ends(b, Js.Raw(q), Fl.Step.ret(Js.Raw(q), x, Con{Fl.Frame{f, ws}, fs}))) -> Met(~limits, q, b, f, us, k, gs):
  (c, (p, Er.comes(k, b, Js.Raw(q), Er.Room(~limits, q), room(~limits, q), gs, c, f, ws, x, fs, en,
    Cc.both(k, Js.Raw(q), gs, f, us, Nothing(), c, p, Cc.find.free(k, Js.Raw(q), Fl.Step.ret(Js.Raw(q), Nothing(), [Fl.Frame{f, us}]), gs, c, p), ws, x, s))))

# r: the call that is there with nothing in the first place
def met.some(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +us: Fl.Val, +k: Nat, +gs: Nc.Holes(), +r: Nc.Beside, +t: A.T(Nc.Holes.are_terms(gs, Fl.Val.con{Nothing(), us})), h: Cc.Ends(k, Js.Raw(q), gs, r, f, us, Nothing()),
  +ws: Fl.Val, +x: Fl.Val, +fs: Z.Fs(), +s: A.Same(gs, Fl.Val.con{Nothing(), us}, Fl.Val.con{x, ws}), +en: E.Ends(b, Js.Raw(q), Fl.Step.ret(Js.Raw(q), x, Con{Fl.Frame{f, ws}, fs}))) -> Met(~limits, q, b, f, us, k, gs):
  match h:
    case Inl{Tuple{a, _}}:
      Pp.not.both(Met(~limits, q, b, f, us, k, gs), Nc.Holes.are_terms(gs, Fl.Val.con{Nothing(), us}), a, t)
    case Inr{Tuple{+c, Tuple{+p, _}}}:
      met.of(~limits, q, b, f, us, k, gs, c, p, ws, x, fs, s, en)

def met.good(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat, +gs: Nc.Holes(), +us: Fl.Val, +o: A.T(Co.Under(hs, gs, gs)), +z: A.T(Nc.Holes.has(gs, 0n)), +t: A.T(Nc.Holes.are_terms(gs, Fl.Val.con{Fl.Val.opq{}, us})),
  same: @+ws: Fl.Val -> @+x: Fl.Val -> A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) -> A.Same(gs, Fl.Val.con{Fl.Val.opq{}, us}, Fl.Val.con{x, ws}),
  +r: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), gs, Fl.Frame{f, us}, Fl.Val.opq{}) == Some{r} : Wa.MB()}, g: E.Good(b, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs})) -> Met(~limits, q, b, f, us, k, gs):
  (+x, (+ws, (+fs, (s, en)))) = g
  met.some(~limits, q, b, f, us, k, gs, r, terms.new(gs, Fl.Val.opq{}, Nothing(), us, {==}, t),
    Cc.both(k, Js.Raw(q), gs, f, us, Fl.Val.opq{}, r, p, Cc.find.free(k, Js.Raw(q), Fl.Step.ret(Js.Raw(q), Fl.Val.opq{}, [Fl.Frame{f, us}]), gs, r, p), us, Nothing(),
      head.new(gs, Nothing(), Fl.Val.opq{}, us, Fl.Val.con{Nothing(), us}, z, A.same.refl(gs, Fl.Val.con{Nothing(), us}))),
    ws, x, fs, head.new(gs, Fl.Val.opq{}, Nothing(), us, Fl.Val.con{x, ws}, z, same(ws)(x)(s)), en)

def Gaps(+k: Nat, +q: Fs.Prog, +f: Nt.Fn, +hs: Nc.Holes(), +vs: Fl.Val) -> Nc.Holes():
  Pp.Gaps(k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs)

def Values(+k: Nat, +q: Fs.Prog, +f: Nt.Fn, +hs: Nc.Holes(), +vs: Fl.Val) -> Fl.Val:
  Pp.Values(k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs, 1n)

def met.made(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat, +c0: Nc.Beside, +rg: A.T(Ns.Range(hs, Fl.Val.length(vs))), h: Pp.Enough(k, Js.Raw(q), f, vs, hs, c0, Pp.made(k, Js.Raw(q), f, vs, hs)),
  g: E.Good(b, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs})) -> Met(~limits, q, b, f, Values(k, q, f, hs, vs), 1n+k, Gaps(k, q, f, hs, vs)):
  (+r, (+p, _)) = h
  +o = {Pp.gaps.over(hs, k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs, Pp.under.self(hs, hs), rg) : A.T(Co.Under(hs, Gaps(k, q, f, hs, vs), Gaps(k, q, f, hs, vs)))}
  met.good(~limits, q, b, f, vs, hs, 1n+k, Gaps(k, q, f, hs, vs), Values(k, q, f, hs, vs), o, {==},
    Pp.gaps.terms(Gaps(k, q, f, hs, vs), k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs, Pp.under.self(Gaps(k, q, f, hs, vs), Gaps(k, q, f, hs, vs))),
    +ws => +x => s => Pp.real.same(k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs, ws, x, o, s), r, p, g)

# The helper of an offer
# ----------------------

# the helper of the cut g for the offer u ends
def Good(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +g: Nt.Fn, u: Pa.Offer) -> Data:
  Z.Over(Nv.Helper.at(~limits, q, g, u, Er.Time(~limits, q, b)))

def cuts.has(q: Fs.Prog, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), h: Nv.Is.cut(q, g, Pa.Offer{f, us, hs})) -> A.Ex(Cu.Cut, z => K.P2(Cr.Is.in(Er.Cuts(q), z), Cr.Names(z, f, g, Fl.Val.length(us)))):
  match q:
    case Fs.Prog{+st, +ps}:
      Cr.has.in(Er.Cuts(Fs.Prog{st, ps}), f, g, Fl.Val.length(us), h)

def offer.met(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +g: Nt.Fn, +f: Nt.Fn, +us: Fl.Val, +k: Nat, +xs: Nc.Holes(), +cut: Nv.Is.cut(q, g, Pa.Offer{f, us, Con{0n, xs}}), h: Met(~limits, q, b, f, us, k, Con{0n, xs})) ->
  Good(~limits, q, b, g, Pa.Offer{f, us, Con{0n, xs}}):
  (+c, (p, r)) = h
  Er.helper(~limits, q, ok, ap, b, f, g, us, Nothing(), k, Con{0n, xs}, {==}, c, p, r, Fl.Val.length(us), cuts.has(q, f, g, us, Con{0n, xs}, cut))

def offer.made(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +g: Nt.Fn, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat, +c0: Nc.Beside, +fd: {Pa.Place.beside(k, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}) == Some{c0} : Wa.MB()},
  +po: Pp.Ok(Pa.Place{Fl.Frame{f, vs}, hs}), gd: E.Good(b, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}), +cut: Nv.Is.cut(q, g, Pp.made(k, Js.Raw(q), f, vs, hs))) -> Good(~limits, q, b, g, Pp.made(k, Js.Raw(q), f, vs, hs)):
  (z, +rg) = po
  offer.met(~limits, q, ok, ap, b, g, f, Values(k, q, f, hs, vs), 1n+k, Pp.Holes(k, Js.Raw(q), Fl.Frame{f, vs}, hs, vs, 1n), cut,
    met.made(~limits, q, b, f, vs, hs, k, c0, rg, Pp.enough(k, Js.Raw(q), f, vs, hs, c0, (z, rg), Pp.beside.exact(k, Js.Raw(q), Fl.Frame{f, vs}, hs, c0, fd)), gd))

def offer.is(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +g: Nt.Fn, +o: Pa.Offer, +u: Pa.Offer, +e: {o == u : Pa.Offer}, +cut: Nv.Is.cut(q, g, u), h: Nv.Is.cut(q, g, o) -> Good(~limits, q, b, g, o)) -> Good(~limits, q, b, g, u):
  %e : Good(~limits, q, b, g, _)
  h((%Equal.sym(Pa.Offer, o, u, e) : Nv.Is.cut(q, g, _); cut))

# there is an offer, so there is a call
def if.some(m: Wa.MB(), +o: Pa.Offer, +u: Pa.Offer, h: {Pa.Offer.if(m, o) == Some{u} : MO()}) -> A.Ex(Nc.Beside, c => {m == Some{c} : Wa.MB()}):
  match m:
    case Some{+c}:
      (c, {==})
    case None{}:
      K.none.some(Pa.Offer, A.Ex(Nc.Beside, c => {None{} == Some{c} : Wa.MB()}), u, h)

def offer.found(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +g: Nt.Fn, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat, +u: Pa.Offer,
  +h: {Pa.Place.offer(k, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}) == Some{u} : MO()}, +po: Pp.Ok(Pa.Place{Fl.Frame{f, vs}, hs}), +gd: E.Good(b, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}), +cut: Nv.Is.cut(q, g, u),
  c: A.Ex(Nc.Beside, c => {Pa.Place.beside(k, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}) == Some{c} : Wa.MB()})) -> Good(~limits, q, b, g, u):
  (+c0, +fd) = c
  offer.is(~limits, q, b, g, Pp.made(k, Js.Raw(q), f, vs, hs), u, Pp.offer.is(Pa.Place.beside(k, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}), c0, Pp.made(k, Js.Raw(q), f, vs, hs), u, fd, h), cut,
    z => offer.made(~limits, q, ok, ap, b, g, f, vs, hs, k, c0, fd, po, gd, z))

def offer.place(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +g: Nt.Fn, p: Pa.Place, +k: Nat, +u: Pa.Offer, +h: {Pa.Place.offer(k, Js.Raw(q), p) == Some{u} : MO()}, +po: Pp.Ok(p), +gd: E.Good(b, Js.Raw(q), p), +cut: Nv.Is.cut(q, g, u)) ->
  Good(~limits, q, b, g, u):
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs}:
      offer.found(~limits, q, ok, ap, b, g, f, vs, hs, k, u, h, po, gd, cut, if.some(Pa.Place.beside(k, Js.Raw(q), Pa.Place{Fl.Frame{f, vs}, hs}), Pp.made(k, Js.Raw(q), f, vs, hs), u, h))

def bind.got(m: E.MP(), +k: Nat, +bs: E.Bs(), +u: Pa.Offer, h: {Maybe.bind(&2, Pa.Place, Pa.Offer, m, x => Pa.Place.offer(k, bs, x)) == Some{u} : MO()}) -> A.Ex(Pa.Place, p => K.P2({m == Some{p} : E.MP()}, {Pa.Place.offer(k, bs, p) == Some{u} : MO()})):
  match m:
    case Some{+p}:
      (p, ({==}, h))
    case None{}:
      K.none.some(Pa.Offer, A.Ex(Pa.Place, p => K.P2({None{} == Some{p} : E.MP()}, {Pa.Place.offer(k, bs, p) == Some{u} : MO()})), u, h)

def needed.at(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, Js.Raw(q), i, rs, tr), +g: Nt.Fn, +u: Pa.Offer, +cut: Nv.Is.cut(q, g, u), +path: Pa.Path, +k: Nat,
  h: A.Ex(Pa.Place, p => K.P2({Pa.Path.fork(Js.Raw(q), path, i, rs) == Some{p} : E.MP()}, {Pa.Place.offer(k, Js.Raw(q), p) == Some{u} : MO()}))) -> Good(~limits, q, b, g, u):
  (+p, (+e, +o)) = h
  offer.place(~limits, q, ok, ap, b, g, p, k, u, o, Pp.path.ok(Js.Raw(q), path, i, rs, p, e), E.place(path, b, Js.Raw(q), i, rs, tr, en, p, e), cut)

def needed(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, Js.Raw(q), i, rs, tr), +g: Nt.Fn, +u: Pa.Offer, +cut: Nv.Is.cut(q, g, u), h: Nv.Needed(q, i, rs, u)) -> Good(~limits, q, b, g, u):
  (+path, (+k, e)) = h
  needed.at(~limits, q, ok, ap, b, i, rs, tr, en, g, u, cut, path, k, bind.got(Pa.Path.fork(Js.Raw(q), path, i, rs), k, Js.Raw(q), u, e))

# No frame gets stuck
# -------------------

def in.one(t: Bool, +j: Nat, +rest: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, +e: {Nat.is_eq(j, i) == t : Bool}, +a: A.T(Nc.Holes.has(hs, j)), +n: A.F(Nc.Holes.has(hs, i)), h: A.F(Nc.Holes.has(rest, i))) -> A.F(Bool.or(t, Nc.Holes.has(rest, i))):
  match t:
    case True{}:
      Pp.not.both(A.F(True{}), Nc.Holes.has(hs, i), n, (%K.eq.nat(j, i, e) : A.T(Nc.Holes.has(hs, _)); a))
    case False{}:
      h

def in.has(gs: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, +a: A.T(Ro.Holes.are_in(gs, hs)), +n: A.F(Nc.Holes.has(hs, i))) -> A.F(Nc.Holes.has(gs, i)):
  match gs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      in.one(Nat.is_eq(j, i), j, rest, hs, i, {==}, K.and.l(Nc.Holes.has(hs, j), Ro.Holes.are_in(rest, hs), a), n, in.has(rest, hs, i, K.and.r(Nc.Holes.has(hs, j), Ro.Holes.are_in(rest, hs), a), n))

def more.same(+gs: Nc.Holes(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +a: A.T(Ro.Holes.are_in(gs, hs)), +s: A.Same(gs, e, u)) -> A.Same(hs, e, u):
  A.same.of(hs, e, u, (A.same.length(gs, e, u, s), +i => n => A.same.at(gs, e, u, i, s, in.has(gs, hs, i, a, n))))

def met.wrong(-X: Type, +b: Nat, +bs: Z.Bs(), +s: Fl.Step, +en: E.Ends(b, bs, s), h: A.Ex(Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step})) -> X:
  (+n, +e) = h
  E.wrong.no(X, b, bs, E.ends.at(n, b, bs, s, Fl.Step.wrong{}, e, en))

def met.stuck(-X: Type, +b: Nat, +bs: Z.Bs(), +s: Fl.Step, +en: E.Ends(b, bs, s), h: A.Ex(Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.stuck{} : Fl.Step})) -> X:
  (+n, +e) = h
  E.stuck.no(X, b, bs, E.ends.at(n, b, bs, s, Fl.Step.stuck{}, e, en))

def either.no(-X: Type, +k: Nat, +b: Nat, +bs: Z.Bs(), +hs: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +fs: Z.Fs(), +en: E.Ends(b, bs, Wa.St(c, u, fs)), h: Si.Same(k, bs, hs, c, u, fs)) -> X:
  match h:
    case Inl{w}:
      met.wrong(X, b, bs, Wa.St(c, u, fs), en, w)
    case Inr{z}:
      met.stuck(X, b, bs, Wa.St(c, u, fs), en, Si.ends(k, bs, Wa.St(c, u, fs), hs, z))

# it gets stuck with e, and the run of the program ends with u
def start.no(ok: Bool, -X: Type, +k: Nat, +b: Nat, +bs: Z.Bs(), +hs: Nc.Holes(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: Z.Fs(), +s: A.Same(hs, e, u), h: Si.Sticks(k, bs, Fl.Step.start(ok, c, e, Nil{}), hs), +en: E.Ends(b, bs, Fl.Step.start(ok, c, u, fs))) -> X:
  match ok:
    case True{}:
      either.no(X, k, b, bs, hs, c, u, fs, en, Si.same(k, bs, c, hs, e, u, Nil{}, fs, s, h))
    case False{}:
      E.wrong.no(X, b, bs, en)

def enter.no(m: Maybe<&2, Fl.Block>, -X: Type, +k: Nat, +b: Nat, +bs: Z.Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: Z.Fs(), +s: A.Same(hs, e, u), h: Si.Sticks(k, bs, Fl.Step.enter(m, Fl.Way.frame{}, e, Nil{}), hs), +en: E.Ends(b, bs, Fl.Step.enter(m, Fl.Way.frame{}, u, fs))) -> X:
  match m:
    case Some{Fl.Block{_, +w, +n, +c}}:
      start.no(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(e)), X, k, b, bs, hs, c, e, u, fs, s, h,
        (%Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)) : E.Ends(b, bs, Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, _), c, u, fs)); en))
    case None{}:
      E.wrong.no(X, b, bs, en)

def place.no(-X: Type, +k: Nat, +b: Nat, +bs: Z.Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +hs: Nc.Holes(), +a: A.T(Ro.Holes.are_in(gs, hs)), h: Si.Sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs), g: E.Good(b, bs, Pa.Place{Fl.Frame{f, vs}, gs})) -> X:
  (+x, (+ws, (+fs, (+s, en)))) = g
  enter.no(Fl.Block.find(bs, f), X, k, b, bs, hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, fs, more.same(gs, hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, a, s), h, en)

def stuck.no(-X: Type, +q: Fs.Prog, +b: Nat, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, Js.Raw(q), i, rs, tr), u: Pa.Offer, h: Nv.Stuck(q, i, rs, u)) -> X:
  match u:
    case Pa.Offer{+f, +us, +hs}:
      (+path, (+vs, (+gs, (+k, (+e, (+a, (_, z))))))) = h
      place.no(X, k, b, Js.Raw(q), f, vs, gs, hs, a, z, E.place(path, b, Js.Raw(q), i, rs, tr, en, Pa.Place{Fl.Frame{f, vs}, gs}, e))

# LEMMA: the helper of each call that the run needs ends
def real(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Er.T(Fs.Prog.is_ok(q)), +ap: Er.T(Ck.Apart(q)), +b: Nat, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, Js.Raw(q), i, rs, tr), +g: Nt.Fn, +u: Pa.Offer, +cut: Nv.Is.cut(q, g, u), h: Nv.Real(q, i, rs, u)) -> Good(~limits, q, b, g, u):
  match h:
    case Inl{n}:
      needed(~limits, q, ok, ap, b, i, rs, tr, en, g, u, cut, n)
    case Inr{z}:
      stuck.no(Good(~limits, q, b, g, u), q, b, i, rs, tr, en, u, z)

# The laws
# --------

# steps for the turns, and more for the helpers
def Both(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat) -> Nat:
  Nat.add(b, Er.Time(~limits, q, b))

def next.same(s: Fl.Step, h: Z.Over(s)) -> {St.Step.is_next(s) == False{} : Bool}:
  match s:
    case Fl.Step.next{+t}:
      h
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def both.good(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +g: Nt.Fn, u: Pa.Offer, h: Good(~limits, q, b, g, u)) -> {St.Step.is_next(Nv.Helper.at(~limits, q, g, u, Both(~limits, q, b))) == False{} : Bool}:
  match u:
    case Pa.Offer{+f, +us, +hs}:
      +s = Fl.Step.app(Er.Role(~limits, q), False{}, Fl.Val.fun{g, us}, Nothing(), [Vf.Hook()])
      next.same(Fl.State.run(Both(~limits, q, b), Er.Role(~limits, q), s), Sb.less(Er.Time(~limits, q, b), Both(~limits, q, b), Er.Role(~limits, q), s, K.le.right(b, Er.Time(~limits, q, b)), h))

def is.more(u: Fs.Turn, h: {Rf.Turn.is_more(u) == True{} : Bool}) -> {u == Fs.Turn.more{} : Fs.Turn}:
  match u:
    case Fs.Turn.more{}:
      {==}
    case Fs.Turn.halt{+o}:
      K.ff({Fs.Turn.halt{o} == Fs.Turn.more{} : Fs.Turn}, h)
    case Fs.Turn.ask{+a, +f}:
      K.ff({Fs.Turn.ask{a, f} == Fs.Turn.more{} : Fs.Turn}, h)
    case Fs.Turn.none{}:
      K.ff({Fs.Turn.none{} == Fs.Turn.more{} : Fs.Turn}, h)
    case Fs.Turn.wrong{}:
      K.ff({Fs.Turn.wrong{} == Fs.Turn.more{} : Fs.Turn}, h)

# a turn that ends in b steps ends in more steps too
def later.no(v: Bool, +b: Nat, +p: Nat, +bs: Z.Bs(), +k: F.Fn(), +j: T.Bytes(), +us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, f: F.Fits(F.Turn(b, bs, k, j), us, asked, tr), +q: {Rf.Turn.is_more(F.Turn(b, bs, k, j)) == v : Bool},
  +e: {F.Turn(Nat.add(b, p), bs, k, j) == Fs.Turn.more{} : Fs.Turn}) -> Empty:
  match v:
    case True{}:
      Tl.fits.not(us, asked, tr, F.Turn(b, bs, k, j), f, is.more(F.Turn(b, bs, k, j), q))
    case False{}:
      Tl.fits.not(us, asked, tr, F.Turn(b, bs, k, j), f, Equal.trans(Fs.Turn, F.Turn(b, bs, k, j), F.Turn(Nat.add(b, p), bs, k, j), Fs.Turn.more{}, Equal.sym(Fs.Turn, F.Turn(Nat.add(b, p), bs, k, j), F.Turn(b, bs, k, j), Rf.turn.stays(b, p, bs, k, j, q)), e))

def later.last(-X: Data, +b: Nat, +p: Nat, +bs: Z.Bs(), +k: F.Fn(), +j: T.Bytes(), +us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, h: K.P2(X, F.Fits(F.Turn(b, bs, k, j), us, asked, tr)), +e: {F.Turn(Nat.add(b, p), bs, k, j) == Fs.Turn.more{} : Fs.Turn}) -> Empty:
  (_, f) = h
  later.no(Rf.Turn.is_more(F.Turn(b, bs, k, j)), b, p, bs, k, j, us, asked, tr, f, {==}, e)

def both.turns(+b: Nat, +c: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: G.Enough(b, Fs.Prog.blocks(q), i, rs, tr)) -> St.Turns.end(Nat.add(b, c), Ro.Run{q, p, i, rs}):
  +t => +n => +us => +asked => +k => +j => at => +e => later.last(F.At(t, b, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), b, c, Fs.Prog.blocks(q), k, j, us, asked, tr, h(t)(n)(us)(asked)(k)(j)(at), e)

# a number of steps with which the run of the program says the trace
def Enough(+q: Fs.Prog, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace) -> Type:
  &b: Nat -> {Fs.Flow.run(b, q, i, rs) == Nu.Trace.end(tr) : Nt.End}

def enough(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), good: St.Run.good(~limits, Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Enough(q, i, rs, tr):
  (+n, (+ds, (+hs, (+r, (+ok, (+eq, _)))))) = good
  %Equal.sym(Fs.Prog, q, Pr.Book.prog(~limits, n, ds, hs), eq) : Enough(_, i, rs, tr)
  Co2.eval.flow(~limits, n, ds, hs, ok, i, rs, ns, tr, (%r : {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; gives))

def enough.steps(+q: Fs.Prog, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: Enough(q, i, rs, tr)) -> Nat:
  match h:
    case Tuple{b, _}:
      b

def enough.says(+q: Fs.Prog, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: Enough(q, i, rs, tr)) -> {Fs.Flow.run.of(enough.steps(q, i, rs, tr, h), Fs.Prog.blocks(q), i, rs) == Nu.Trace.end(tr) : Nt.End}:
  match h:
    case Tuple{+b, e}:
      e

# it is enough for each turn of the session
def enough.holds(+q: Fs.Prog, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: Enough(q, i, rs, tr)) -> G.Enough(enough.steps(q, i, rs, tr, h), Fs.Prog.blocks(q), i, rs, tr):
  match h:
    case Tuple{+b, +e}:
      +t => +n => +us => +asked => +k => +j => at => F.back(b, Fs.Prog.blocks(q), i, rs, tr, e, t, n, us, asked, k, j, at)

# the run says the same with more steps
def run.more(+b: Nat, +c: Nat, +bs: Z.Bs(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, +e: {Fs.Flow.run.of(b, bs, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> F.Ends(Fs.Flow.run.of(Nat.add(b, c), bs, i, rs)):
  +w = {(%Equal.sym(Nt.End, Fs.Flow.run.of(b, bs, i, rs), Nu.Trace.end(tr), e) : F.Ends(_); F.ends.not(tr)) : F.Ends(Fs.Flow.run.of(b, bs, i, rs))}
  %Equal.sym(Fs.Turn, F.Turn(Nat.add(b, c), bs, None{}, i), F.Turn(b, bs, None{}, i), Rf.turn.stays(b, c, bs, None{}, i, Rf.turns.more(rs, F.Turn(b, bs, None{}, i), b, bs, w))) : F.Ends(Fs.Flow.turns(rs, _, Nat.add(b, c), bs))
  %Equal.sym(Nt.End, Fs.Flow.turns(rs, F.Turn(b, bs, None{}, i), Nat.add(b, c), bs), Fs.Flow.turns(rs, F.Turn(b, bs, None{}, i), b, bs), Rf.turns.stays(rs, F.Turn(b, bs, None{}, i), b, c, bs, w)) : F.Ends(_)
  w

# the bound of both laws
def bound(~limits: Cfg.Limits) -> St.Bounds(~limits):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => Both(~limits, q, enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)))

def ends.good(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), good: St.Run.good(~limits, Ro.Run{q, p, i, rs}), +b: Nat, +tr: Sn.Session.Trace, en: G.Enough(b, Js.Raw(q), i, rs, tr), +u: Pa.Offer, h: Nv.Real(q, i, rs, u), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u)) ->
  {St.Step.is_next(Nv.Helper.at(~limits, q, g, u, Both(~limits, q, b))) == False{} : Bool}:
  (_, (_, (_, (_, (_, (_, (+ok, +ap))))))) = good
  both.good(~limits, q, b, g, u, real(~limits, q, ok, ap, b, i, rs, tr, en, g, u, cut, h))

# FACT
def ends(~limits: Cfg.Limits) -> St.Ends.law(~limits, ~bound(~limits)):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => +u => h => +g => +cut =>
    ends.good(~limits, q, p, i, rs, good, enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)), tr, enough.holds(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)), u, h, g, cut)

# FACT: this number is enough for the turns too
def turns(~limits: Cfg.Limits) -> St.Turns.law(~limits, ~bound(~limits)):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => both.turns(enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)), Er.Time(~limits, q, enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives))), q, p, i, rs, tr,
    enough.holds(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)))

# FACT: with this number of steps for each turn the whole run ends
def run(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +good: St.Run.good(~limits, Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  F.Ends(Fs.Flow.run.of(bound(~limits)(q)(p)(i)(rs)(good)(ns)(tr)(gives), Fs.Prog.blocks(q), i, rs)):
  run.more(enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)), Er.Time(~limits, q, enough.steps(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives))), Fs.Prog.blocks(q), i, rs, tr, enough.says(q, i, rs, tr, enough(~limits, q, p, i, rs, good, ns, tr, gives)))

# With the limits of the WASM target
# ----------------------------------

def ends.wasm() -> St.Ends.law(~Tune.limits(), ~bound(~Tune.limits())):
  ends(~Tune.limits())

def turns.wasm() -> St.Turns.law(~Tune.limits(), ~bound(~Tune.limits())):
  turns(~Tune.limits())

def run.wasm(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +good: St.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  F.Ends(Fs.Flow.run.of(bound(~Tune.limits())(q)(p)(i)(rs)(good)(ns)(tr)(gives), Fs.Prog.blocks(q), i, rs)):
  run(~Tune.limits(), q, p, i, rs, good, ns, tr, gives)

# With those of the SPIR-V target
# ------------------------------

def ends.spirv() -> St.Ends.law(~Tus.limits(), ~bound(~Tus.limits())):
  ends(~Tus.limits())

def turns.spirv() -> St.Turns.law(~Tus.limits(), ~bound(~Tus.limits())):
  turns(~Tus.limits())

def run.spirv(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +good: St.Run.good(~Tus.limits(), Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  F.Ends(Fs.Flow.run.of(bound(~Tus.limits())(q)(p)(i)(rs)(good)(ns)(tr)(gives), Fs.Prog.blocks(q), i, rs)):
  run(~Tus.limits(), q, p, i, rs, good, ns, tr, gives)
