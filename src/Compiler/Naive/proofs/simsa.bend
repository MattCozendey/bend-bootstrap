# Naive: a spine runs its arguments
# =================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./arity.bend as Ar
import ./ctx.bend as Cx
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./sigs.bend as Sg
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Sz
import ./state3.bend as S3
import ./spine.bend as Sn
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/shared.bend as Sd
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# The machine
# -----------

# the frame that waits for the function, and then runs the argument
def WF(+f: Cd.Code, +dead: Bool, +ox: Nv.Out, +vs: Cd.Val) -> Cd.Frame:
  Cd.Frame{Nv.Code.then(f, S.xc(dead, ox)), P.en1(P.pick(N.ms(ox), vs))}

def KG(+of: Nv.Out, +ox: Nv.Out, +dead: Bool, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Data:
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(Nv.Out.code(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Te2.app.loc(dead), dead, ox, vs), fs}))

def k.gen(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, h: Ki.No(Sn.goes(S.spn(of)))) -> KG(of, ox, dead, kd, vs, fs):
  match of ox:
    case Nv.Out{+sf, +cf, _, _, Nv.Spine.none{}} Nv.Out{+sx, +cx, +rx, _, _}:
      P.wait.run2(sx, sf, Nv.Code.then(Te2.app.loc(dead), Nv.Code.pick(dead, cx, rx)), cf, kd, vs, fs)
    case Nv.Out{+sf, +cf, _, _, Nv.Spine.of{_, _, 0n}} Nv.Out{+sx, +cx, +rx, _, _}:
      P.wait.run2(sx, sf, Nv.Code.then(Te2.app.loc(dead), Nv.Code.pick(dead, cx, rx)), cf, kd, vs, fs)
    case Nv.Out{+sf, +cf, +rf, +af, Nv.Spine.of{+k, +n, 1n++r}} Nv.Out{_, _, _, _, _}:
      Ki.ft(KG(Nv.Out{sf, cf, rf, af, Nv.Spine.of{k, n, 1n+r}}, ox, dead, kd, vs, fs), h)

# The frame of a call of k. ds: which arguments are dead, the last one first
def CF(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>) -> Cd.Frame:
  Cd.Frame{Nv.Spine.call(ds, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}

# the code of a call of a def starts, with two arguments or more
def k.sp1(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +d: Bool, +b: List<&2, Bool>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Con{d, b}, 1n+r} : Nv.Spine}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs),
    N.St(S.ac(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Nv.Spine.next(), dead, ox, vs), Con{CF(k, Con{dead, Con{d, b}}), fs}})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      +X = Nv.Code.pick(dead, cx, rx)
      +F0 = CF(k, Con{dead, Con{d, b}})
      +F1 = {Con{F0, fs} : List<&2, Cd.Frame>}
      -t1 = N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Te2.then.next(X), P.en1(P.pick(sx, vs))}, F1})
      +c1 = Nv.Code.wait(sx, sf, Te2.then.next(X), af)
      +E1 = P.en1(P.pick(Nv.Mask.or(sf, sx), vs))
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Con{d, b}, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), vs)), fs), t1)
      K.kr.trans2(kd, N.St(Cd.Code.push{Nv.Spine.call(Con{dead, Con{d, b}}, Nv.Atom.e(), 1n, k, Nil{}), Nil{}, c1}, E1, fs), N.St(c1, E1, F1), t1, (1n, {==}),
        P.wait.run2(sx, sf, Te2.then.next(X), af, kd, vs, F1))

# the code of a call of a def starts, with one argument
def k.sp0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      +c0 = {Cd.Code.call{k, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]} : Cd.Code}
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{c0, Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{c0, Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# the code of the arguments, with one
def k.a0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(S.ac(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, 1n+r}, e) : K.KR1(kd, N.St(S.ac(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox)), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{Nv.Spine.first(), Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# which arguments of App q f x are dead
def ao.spd(of: Nv.Out, ox: Nv.Out, +dead: Bool, -k: List<&2, Word(8n)>, +b: List<&2, Bool>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}) -> {S.spd(S.spn(Sn.AO(dead, of, ox))) == Con{dead, b} : List<&2, Bool>}:
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{_, _, _, _, _}:
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, b, 1n+r}, e) : {S.spd(S.spn(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, ox))) == Con{dead, b} : List<&2, Bool>}
      {==}

# The def of a spine
# ------------------

def sg.n(g: Maybe<&2, Nv.Sig>) -> Nat:
  match g:
    case Some{Nv.Sig.fun{n}}:
      n
    case _:
      0n

def sg.is(g: Maybe<&2, Nv.Sig>) -> Bool:
  match g:
    case Some{Nv.Sig.fun{_}}:
      True{}
    case _:
      False{}

def DN(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat) -> Data:
  Sigma<&2, &2, Bk.Term, v => Ki.P2(S.DefOk(ds, k, v), S.Few(n, v))>

# a spine with no argument is the name
def zero.is(-f: Bk.Term, -sg: Nm.Trie<Nv.Sig>, -tn: List<&2, Bool>, -p: Nv.Spine, -k: List<&2, Word(8n)>, -r: Nat, w: Sn.SV<sg, f, tn, p>, e: {p == Nv.Spine.of{k, Nil{}, r} : Nv.Spine}) -> {Bk.Term.Ref{k} == f : Bk.Term}:
  match w:
    case Sn.SV.ref{+k0, +m, eu, _, ep}:
      %eu : {Bk.Term.Ref{k} == _ : Bk.Term}
      %Equal.trans(Nv.Spine, Nv.Spine.of{k, Nil{}, r}, p, Nv.Spine.of{k0, Nil{}, m}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, r}, e), ep) : {Bk.Term.Ref{Sn.pk(Nv.Spine.of{k, Nil{}, r})} == Bk.Term.Ref{Sn.pk(_)} : Bk.Term}
      {==}
    case Sn.SV.app{+q, _, _, +k0, +b0, +r0, _, _, _, ep}:
      Sn.zero.no({Bk.Term.Ref{k} == f : Bk.Term}, k, r, k0, Cd.Quan.is_dead(q), b0, r0, (%e : {_ == Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0} : Nv.Spine}; ep))
    case Sn.SV.none{ep}:
      Sn.none.no({Bk.Term.Ref{k} == f : Bk.Term}, k, Nil{}, r, (%ep : {_ == Nv.Spine.of{k, Nil{}, r} : Nv.Spine}; e))

def ref.ms(g: Maybe<&2, Nv.Sig>, -k: List<&2, Word(8n)>) -> {N.ms(Nv.Ref.out(k, g)) == Nil{} : List<&2, Bool>}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

# The arguments of a call
# -----------------------

def sa.w1(d: Bool, +f: Bk.Term, +x: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> {4n+Wt.uw(f, ws, Sd.Nat.if(d, 2n+a, 1n+Wt.uw(x, ws, 2n+a))) == 2n+Wt.uw(f, ws, Sd.Nat.if(d, 4n+a, 2n+Wt.uw(x, ws, 3n+a))) : Nat}:
  match d:
    case True{}:
      %Equal.sym(Nat, Wt.uw(f, ws, 4n+a), 2n+Wt.uw(f, ws, 2n+a), Wt.uw.add(2n, f, ws, 2n+a)) : {2n+2n+Wt.uw(f, ws, 2n+a) == 2n+_ : Nat}
      {==}
    case False{}:
      +U = Wt.uw(x, ws, 2n+a)
      %Equal.sym(Nat, Wt.uw(x, ws, 3n+a), 1n+U, Wt.uw.s(x, ws, 2n+a)) : {2n+2n+Wt.uw(f, ws, 1n+U) == 2n+Wt.uw(f, ws, 2n+_) : Nat}
      %Equal.sym(Nat, Wt.uw(f, ws, 3n+U), 2n+Wt.uw(f, ws, 1n+U), Wt.uw.add(2n, f, ws, 1n+U)) : {2n+2n+Wt.uw(f, ws, 1n+U) == 2n+_ : Nat}
      {==}

def SAR(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -u: Bk.Term, -es: Gh.G, -k: List<&2, Word(8n)>, -v: Bk.Term, -rest: List<&2, S.SI>, -fs: List<&2, S.Fr>) -> Data:
  S.Res<ds, kf, S.Cf.sa{u, es, k, v, rest, fs}>

# the first argument runs
def sa0(q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +x: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds),
  +em: {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, +hc: S.CntOk(0n, rest, v)) -> SAR(ds, kf, Bk.Term.App{q, Bk.Term.Ref{k}, x}, es, k, v, rest, fs):
  match q:
    case Bk.Quan.Q0{}:
      +t3 = Nv.Book.code(ds)
      +t1 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(True{}, S.xo(t1, f, es), S.xo(t1, x, es))
      +VS = Gh.val(t1, es)
      +kf2 = S.kfs(t1, fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, fs} : S.Cf}
      +g = Rw.RAW(ds, x, es)
      +s2 = {S.Cf.sp{k, v, q, g, Gh.G.nil{}, rest, es, fs} : S.Cf}
      +K2 = S.spf(t1, rest, es, k, [True{}], kf2)
      +F1 = {Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, K2} : List<&2, Cd.Frame>}
      +t2 = Rk.RS(ds, x, es, F1)
      +ts = S.agS(rest, Gh.te(es))
      +x0 = Gh.subst.te(x, es)
      +vg = Gh.val(t1, g)
      +tt = {Bk.Term.App{q, f, x0} : Bk.Term}
      +B = S.Bo(S.tms(s), kf)
      S3.go.x(ds, kf, s, s2, {==}, (hd, ({==}, Rw.raw.wf(x, ds, es, hs), {==}), hs, hf, hc),
        Pk.kb.pre(t3, S.kst(ds, s, kf), t2, S.kst(ds, s2, kf), B, K.kr.of1(t3, S.kst(ds, s, kf), t2,
          (%Sn.app.run(t1, Gh.tns(es), q, f, x, em) : K.KR1(t3, N.St(S.ac(_), S.xe(_, VS), S.spf(t1, rest, es, k, S.spd(S.spn(_)), kf2)), t2);
            (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [True{}], ao.spd(S.xo(t1, f, es), S.xo(t1, x, es), True{}, k, Nil{}, r, ef)) : K.KR1(t3, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t1, rest, es, k, _, kf2)), t2);
              k.a0(S.xo(t1, f, es), S.xo(t1, x, es), True{}, t3, VS, K2, k, r, ef, ref.ms(Te.get.of(k, ds), k))
              : K.KR1(t3, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t1, rest, es, k, S.spd(S.spn(oA)), kf2)), t2))
            : K.KR1(t3, S.kst(ds, s, kf), t2))),
          Pk.kb.trans(t3, t2, Cd.Step.ret(vg, F1), S.kst(ds, s2, kf), B,
            Pk.kb.mono(t3, t2, Cd.Step.ret(vg, F1), Rk.RB(x, es, F1), B, Bd.sp.raw(fs, ds, kf, rest, es, k, [True{}], Sz.sz(x0), 0n, tt, hf, hs, L.le([Sz.sz(x0)], Nil{}, L.P{L.P{L.M{5n, L.V{0n}}, L.M{2n, L.P{L.C{2n}, L.C{0n}}}}, L.C{4n}}, L.M{5n, L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}}, {==})), Rk.raw.k(x, ds, es, F1, hs)),
            (K.rw(Cd.Val.con{vg, Cd.Val.nil{}}, K2), (1n, {==}), Bd.sp.end(fs, ds, kf, rest, es, k, [True{}], Wd.w(vg), tt, hf, hs, L.le([Wd.w(vg), Sz.sz(x0)], [L.f.M2()], L.P{L.M{2n, L.V{0n}}, L.C{4n}}, L.M{5n, L.P{L.C{1n}, L.P{L.C{1n}, L.V{1n}}}}, (Rk.raw.vb(x, ds, es, hs), {==})))))),
        S3.rv.lift(ds, fs, hf, El.Term.spine(ts, Bk.Term.App{q, f, x0}), S.mw(s), El.Term.spine(ts, Bk.Term.App{q, f, Gh.tm(g)}), S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(ts, Bk.Term.App{q, f, z}), x0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), x0, Rw.raw.tm(x, ds, es))), 3n, {==}}))
    case Bk.Quan.Q1{}:
      +t5 = Nv.Book.code(ds)
      +t4 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(False{}, S.xo(t4, f, es), S.xo(t4, x, es))
      +VS = Gh.val(t4, es)
      +kf2 = S.kfs(t4, fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, q, rest, es}, fs}} : S.Cf}
      -t6 = S.kst(ds, s2, kf)
      +K2 = S.spf(t4, rest, es, k, [False{}], kf2)
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf), 0n, Bd.bz(ds, s, s2, kf),
        (%Sn.app.run(t4, Gh.tns(es), q, f, x, em) : K.KR1(t5, N.St(S.ac(_), S.xe(_, VS), S.spf(t4, rest, es, k, S.spd(S.spn(_)), kf2)), t6);
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(t4, f, es), S.xo(t4, x, es), False{}, k, Nil{}, r, ef)) : K.KR1(t5, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t4, rest, es, k, _, kf2)), t6);
            k.a0(S.xo(t4, f, es), S.xo(t4, x, es), False{}, t5, VS, K2, k, r, ef, ref.ms(Te.get.of(k, ds), k))
            : K.KR1(t5, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t4, rest, es, k, S.spd(S.spn(oA)), kf2)), t6))
          : K.KR1(t5, S.kst(ds, s, kf), t6)),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, {==}, Con{El.Arg{q, Gh.subst.te(x, es)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          (%Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b)) : {4n+2n+Wt.uw(x, Wt.gws(es), 2n+b) == 4n+_ : Nat}; {==}))}
    case Bk.Quan.Q2{}:
      +t8 = Nv.Book.code(ds)
      +t7 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(False{}, S.xo(t7, f, es), S.xo(t7, x, es))
      +VS = Gh.val(t7, es)
      +kf2 = S.kfs(t7, fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, q, rest, es}, fs}} : S.Cf}
      -t9 = S.kst(ds, s2, kf)
      +K2 = S.spf(t7, rest, es, k, [False{}], kf2)
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf), 0n, Bd.bz(ds, s, s2, kf),
        (%Sn.app.run(t7, Gh.tns(es), q, f, x, em) : K.KR1(t8, N.St(S.ac(_), S.xe(_, VS), S.spf(t7, rest, es, k, S.spd(S.spn(_)), kf2)), t9);
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(t7, f, es), S.xo(t7, x, es), False{}, k, Nil{}, r, ef)) : K.KR1(t8, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t7, rest, es, k, _, kf2)), t9);
            k.a0(S.xo(t7, f, es), S.xo(t7, x, es), False{}, t8, VS, K2, k, r, ef, ref.ms(Te.get.of(k, ds), k))
            : K.KR1(t8, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t7, rest, es, k, S.spd(S.spn(oA)), kf2)), t9))
          : K.KR1(t8, S.kst(ds, s, kf), t9)),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, {==}, Con{El.Arg{q, Gh.subst.te(x, es)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          (%Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b)) : {4n+2n+Wt.uw(x, Wt.gws(es), 2n+b) == 4n+_ : Nat}; {==}))}

# the arguments of the spine u run
def sa(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +u: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), h: S.SaOk(Nv.Sigs.of(ds), u, es, k, rest, v)) ->
  SAR(ds, kf, u, es, k, v, rest, fs):
  (+d, +b, +r, +e, hc) = h
  -t6 = SAR(ds, kf, u, es, k, v, rest, fs)
  +t4 = Nv.Book.code(ds)
  -t3: Nv.Spine = Nv.Spine.of{k, Con{d, b}, r}
  +t1 = Nv.Sigs.of(ds)
  -t9 = S.spn(S.xo(t1, u, es))
  {\{Sn.SV.app: +q => +f => +x => +k0 => +b0 => +r0 => eu => +em => ef => ep => (-t7 = S.spn(S.xo(t1, f, es)); (+t5 = Cd.Quan.is_dead(q); (-t2: Nv.Spine = Nv.Spine.of{k0, Con{t5, b0}, r0}; (%eu : SAR(ds, kf, _, es, k, v, rest, fs); +e1 = {Equal.trans(Nv.Spine, t2, t9, t3, Equal.sym(Nv.Spine, t9, t2, ep), e) : {t2 == t3 : Nv.Spine}}; +ek = {Equal.cong(Nv.Spine, List<&2, Word(8n)>, z => Sn.pk(z), t2, t3, e1) : {k0 == k : List<&2, Word(8n)>}}; +en = {Equal.cong(Nv.Spine, List<&2, Bool>, z => {\{Nil: Nil{}; \{Con: _ => r2 => r2; \{}}} : @b3: List<&2, Bool> -> List<&2, Bool>}(Sn.pl(z)), t2, t3, e1) : {b0 == b : List<&2, Bool>}}; {\{Nil: +ef2 => hc2 => (+e22 = {Equal.sym(Bk.Term, Bk.Term.Ref{k}, f, zero.is(f, t1, Gh.tns(es), t7, k, 1n+r0, Sn.sv(f, t1, Gh.tns(es)), ef2)) : {f == Bk.Term.Ref{k} : Bk.Term}}; %Equal.sym(Bk.Term, f, Bk.Term.Ref{k}, e22) : SAR(ds, kf, Bk.Term.App{q, _, x}, es, k, v, rest, fs); sa0(q, ds, kf, x, es, k, v, rest, fs, hd, hs, hf, (%e22 : {Nv.Call.mode(El.Term.takes(El.Term.head(_)), t5, x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}; em : {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), t5, x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}), r0, (%e22 : {S.spn(S.xo(t1, _, es)) == Nv.Spine.of{k, Nil{}, 1n+r0} : Nv.Spine}; ef2 : {S.spn(S.xo(t1, Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r0} : Nv.Spine}), hc2)); \{Con: +d0 => +b02 => +ef2 => hc2 => (+t = El.Term.spine(S.agS(Con{S.SI{q, x}, rest}, Gh.te(es)), Gh.subst.te(f, es)); +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, fs} : S.Cf}; +s2 = {S.Cf.sa{f, es, k, v, Con{S.SI{q, x}, rest}, fs} : S.Cf}; -t8 = S.kst(ds, s2, kf); +d2 = t5; +of = S.xo(t1, f, es); +ox = S.xo(t1, x, es); +oA = Sn.AO(d2, of, ox); +VS = Gh.val(t1, es); +kf2 = S.kfs(t1, fs, kf); +B = {Con{d0, b02} : List<&2, Bool>}; +K2 = S.spf(t1, rest, es, k, Con{d2, B}, kf2); S.Res.go{s2, {==}, (hd, hs, hf, (d0, b02, 1n+r0, ef2, (%Equal.sym(Nat, Nat.add(S.bln(b02), 1n+S.sln(rest)), 1n+Nat.add(S.bln(b02), S.sln(rest)), Ki.add.succ(S.bln(b02), S.sln(rest))) : S.Few(_, v); hc2))), 0n, Bd.bz(ds, s, s2, kf), (%Sn.app.run(t1, Gh.tns(es), q, f, x, em) : K.KR1(t4, N.St(S.ac(_), S.xe(_, VS), S.spf(t1, rest, es, k, S.spd(S.spn(_)), kf2)), t8); (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), Con{d2, B}, ao.spd(of, ox, d2, k, B, r0, ef2)) : K.KR1(t4, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t1, rest, es, k, _, kf2)), t8); (%Equal.sym(List<&2, Bool>, S.spd(S.spn(of)), B, (%ef2 : {S.spd(S.spn(of)) == S.spd(_) : List<&2, Bool>}; {==})) : K.KR1(t4, N.St(S.ac(oA), S.xe(oA, VS), K2), N.St(S.ac(of), S.xe(of, VS), Con{WF(Nv.Spine.next(), d2, ox, VS), S.spf(t1, rest, es, k, Con{d2, _}, kf2)})); {\{Nv.Out: +sf => +cf => +rf => +af => p2 => \{Nv.Out: +sx => +cx => +rx => +w170 => +w171 => e2 => (+X = Nv.Code.pick(d2, cx, rx); %Equal.sym(Nv.Spine, p2, Nv.Spine.of{k, Con{d0, b02}, 1n+r0}, e2) : K.KR1(t4, N.St(S.ac(Sn.AO(d2, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, w170, w171})), P.en1(P.pick(N.ms(Sn.AO(d2, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, w170, w171})), VS)), K2), N.St(af, P.en1(P.pick(sf, VS)), Con{Cd.Frame{Te2.then.next(X), P.en1(P.pick(sx, VS))}, K2})); P.wait.run2(sx, sf, Te2.then.next(X), af, t4, VS, K2)); \{}}; \{}} : @of2: Nv.Out -> @ox2: Nv.Out -> @e2: {S.spn(of2) == Nv.Spine.of{k, Con{d0, b02}, 1n+r0} : Nv.Spine} -> K.KR1(t4, N.St(S.ac(Sn.AO(d2, of2, ox2)), P.en1(P.pick(N.ms(Sn.AO(d2, of2, ox2)), VS)), K2), N.St(S.ac(of2), P.en1(P.pick(N.ms(of2), VS)), Con{WF(Nv.Spine.next(), d2, ox2, VS), K2}))}(of, ox, ef2) : K.KR1(t4, N.St(S.ac(oA), S.xe(oA, VS), K2), t8)) : K.KR1(t4, N.St(S.ac(oA), S.xe(oA, VS), S.spf(t1, rest, es, k, S.spd(S.spn(oA)), kf2)), t8)) : K.KR1(t4, S.kst(ds, s, kf), t8)), S3.rv.lift(ds, fs, hf, t, S.mw(s), t, S.mw(s2), Cx.Pg.same{{==}, 1n, sa.w1(t5, f, x, Wt.gws(es), S.spw(rest, Wt.gws(es), S.fw(fs)))})}); \{}}} : @b2: List<&2, Bool> -> @+ef2: {t7 == Nv.Spine.of{k, b2, 1n+r0} : Nv.Spine} -> @hc2: S.CntOk(S.bln(b2), rest, v) -> SAR(ds, kf, Bk.Term.App{q, f, x}, es, k, v, rest, fs)}(b0, (%ek : {t7 == Nv.Spine.of{_, b0, 1n+r0} : Nv.Spine}; ef : {t7 == Nv.Spine.of{k, b0, 1n+r0} : Nv.Spine}), (%Equal.sym(List<&2, Bool>, b0, b, en) : S.CntOk(S.bln(_), rest, v); hc : S.CntOk(S.bln(b0), rest, v))))))); \{Sn.SV.ref: k0 => m => _ => _ => ep => Sn.zero.no(t6, k0, m, k, d, b, r, (%ep : {_ == t3 : Nv.Spine}; e)); \{Sn.SV.none: ep => Sn.none.no(t6, k, Con{d, b}, r, (%ep : {_ == t3 : Nv.Spine}; e)); \{}}}} : @w2: Sn.SV<t1, u, Gh.tns(es), t9> -> t6}(Sn.sv(u, t1, Gh.tns(es)))
