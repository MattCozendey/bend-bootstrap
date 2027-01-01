# Naive: a spine runs its arguments
# =================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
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
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./state3.bend as S3
import ./spine.bend as Sn
import ../../../Shared/proofs/nums.bend as Nu

# The machine
# -----------

# the frame that waits for the function, and then runs the argument
def WF(+f: Cd.Code, +dead: Bool, +ox: Nv.Out, +vs: Cd.Val) -> Cd.Frame:
  Cd.Frame{Nv.Code.then(f, S.xc(dead, ox)), P.en1(P.pick(N.ms(ox), vs))}

def KG(+of: Nv.Out, +ox: Nv.Out, +dead: Bool, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Data:
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(Nv.Out.code(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, dead, ox, vs), fs}))

def k.gen(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, h: {Sn.goes(S.spn(of)) == False{} : Bool}) -> KG(of, ox, dead, kd, vs, fs):
  match of ox:
    case Nv.Out{+sf, +cf, _, _, Nv.Spine.none{}} Nv.Out{+sx, +cx, +rx, _, _}:
      P.wait.run2(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Nv.Code.pick(dead, cx, rx)), cf, kd, vs, fs)
    case Nv.Out{+sf, +cf, _, _, Nv.Spine.of{_, _, 0n}} Nv.Out{+sx, +cx, +rx, _, _}:
      P.wait.run2(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Nv.Code.pick(dead, cx, rx)), cf, kd, vs, fs)
    case Nv.Out{+sf, +cf, +rf, +af, Nv.Spine.of{+k, +n, 1n++r}} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      K.ft(KG(Nv.Out{sf, cf, rf, af, Nv.Spine.of{k, n, 1n+r}}, Nv.Out{sx, cx, rx, ax, px}, dead, kd, vs, fs), h)

# The frame of a call of k. ds: which arguments are dead, the last one first
def CF(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>) -> Cd.Frame:
  Cd.Frame{Nv.Spine.call(ds, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}

# the code of a call of a def starts, with two arguments or more
def k.sp1(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +d: Bool, +b: List<&2, Bool>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Con{d, b}, 1n+r} : Nv.Spine}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs),
    N.St(S.ac(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Nv.Spine.next(), dead, ox, vs), Con{CF(k, Con{dead, Con{d, b}}), fs}})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +X = Nv.Code.pick(dead, cx, rx)
      +F0 = CF(k, Con{dead, Con{d, b}})
      +F1 = {Con{F0, fs} : List<&2, Cd.Frame>}
      +c1 = Nv.Code.wait(sx, sf, Nv.Code.then(Nv.Spine.next(), X), af)
      +E1 = P.en1(P.pick(Nv.Mask.or(sf, sx), vs))
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Con{d, b}, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(), X), P.en1(P.pick(sx, vs))}, F1}))
      K.kr.trans2(kd, N.St(Cd.Code.push{Nv.Spine.call(Con{dead, Con{d, b}}, Nv.Atom.e(), 1n, k, Nil{}), Nil{}, c1}, E1, fs), N.St(c1, E1, F1), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(), X), P.en1(P.pick(sx, vs))}, F1}), (1n, {==}),
        P.wait.run2(sx, sf, Nv.Code.then(Nv.Spine.next(), X), af, kd, vs, F1))

# the code of the arguments, with more than one
def k.a1(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +d: Bool, +b: List<&2, Bool>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Con{d, b}, 1n+r} : Nv.Spine}) ->
  K.KR1(kd, N.St(S.ac(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.ac(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Nv.Spine.next(), dead, ox, vs), fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +X = Nv.Code.pick(dead, cx, rx)
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Con{d, b}, 1n+r}, e) : K.KR1(kd, N.St(S.ac(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(), X), P.en1(P.pick(sx, vs))}, fs}))
      P.wait.run2(sx, sf, Nv.Code.then(Nv.Spine.next(), X), af, kd, vs, fs)

# the code of a call of a def starts, with one argument
def k.sp0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +c0 = {Cd.Code.call{k, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]} : Cd.Code}
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{c0, Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{c0, Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# the code of the arguments, with one
def k.a0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(S.ac(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, 1n+r}, e) : K.KR1(kd, N.St(S.ac(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{Nv.Spine.first(), Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# which arguments of App q f x are dead
def ao.spd(of: Nv.Out, ox: Nv.Out, +dead: Bool, -k: List<&2, Word(8n)>, +b: List<&2, Bool>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}) -> {S.spd(S.spn(Sn.AO(dead, of, ox))) == Con{dead, b} : List<&2, Bool>}:
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, b, 1n+r}, e) : {S.spd(S.spn(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px}))) == Con{dead, b} : List<&2, Bool>}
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

def lt.self(n: Nat, -r: Nat) -> {Nat.is_lt(n, 1n+Nat.add(n, r)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p, r)

def few.at(a: Maybe<&2, Nat>, +p: Nat, +r: Nat, e: {Some{Nv.Sig.of(True{}, a)} == Some{Nv.Sig.fun{1n+Nat.add(p, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> {Ar.few(a, 1n+p) == True{} : Bool}:
  match a:
    case Some{1n++m}:
      +l = {1n+Nat.min(m, Nu.n18()) : Nat}
      K.p2.fst({Nat.is_lt(1n+p, 1n+m) == True{} : Bool}, {Nat.is_lt(1n+p, Nu.n19()) == True{} : Bool}, Ar.lt.min(1n+p, 1n+m, Nu.n19(),
        (%Equal.sym(Nat, l, 1n+Nat.add(1n+p, r), Equal.trans(Nat, l, 1n+Nat.add(p, 1n+r), 2n+Nat.add(p, r), Equal.cong(Maybe<&2, Nv.Sig>, Nat, g => sg.n(g), Some{Nv.Sig.fun{l}}, Some{Nv.Sig.fun{1n+Nat.add(p, 1n+r)}}, e), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+r), 1n+Nat.add(p, r), K.add_succ(p, r)))) : {Nat.is_lt(1n+p, _) == True{} : Bool};
          lt.self(1n+p, r) : {Nat.is_lt(1n+p, l) == True{} : Bool})))
    case Some{0n}:
      K.ff({Ar.few(Some{0n}, 1n+p) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n, 1n+Nat.add(p, 1n+r)), True{}, Equal.cong(Maybe<&2, Nv.Sig>, Bool, g => Nat.is_lt(1n, sg.n(g)), Some{Nv.Sig.fun{1n}}, Some{Nv.Sig.fun{1n+Nat.add(p, 1n+r)}}, e),
        (%Equal.sym(Nat, Nat.add(p, 1n+r), 1n+Nat.add(p, r), K.add_succ(p, r)) : {Nat.is_lt(0n, _) == True{} : Bool}; {==} : {Nat.is_lt(1n, 1n+Nat.add(p, 1n+r)) == True{} : Bool})))
    case None{}:
      {==}

# n is less than the arity
def few.of(n: Nat, +r: Nat, +v: Bk.Term, e: {Some{Nv.Sig.of(True{}, Nv.Term.arity(v))} == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> S.Few(n, v):
  match n:
    case 0n:
      {==}
    case 1n++p:
      few.at(Nv.Term.arity(v), p, r, e)

def DN(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat) -> Data:
  Sigma<&2, &2, Bk.Term, v => K.P2(S.DefOk(ds, k, v), S.Few(n, v))>

def def.tk(tk: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat, +r: Nat, +v: Bk.Term, eb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +et: {Nv.Term.is_fun(v) == tk : Bool}, +e: {Some{Nv.Sig.of(tk, Nv.Term.arity(v))} == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> DN(ds, k, n):
  match tk:
    case True{}:
      (v, (eb, et), few.of(n, r, v, e))
    case False{}:
      K.ff(DN(ds, k, n), Equal.cong(Maybe<&2, Nv.Sig>, Bool, g => sg.is(g), Some{Nv.Sig.run{}}, Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, e))

def def.go(m: Maybe<Bk.Term>, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat, +r: Nat, eb: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, e: {Sg.sgm(m) == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> DN(ds, k, n):
  match m:
    case Some{+v}:
      def.tk(Nv.Term.is_fun(v), ds, k, n, r, v, eb, {==}, e)
    case None{}:
      K.ff(DN(ds, k, n), Equal.cong(Maybe<&2, Nv.Sig>, Bool, g => sg.is(g), None{}, Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, e))

# the def of a spine that takes more arguments
def def.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: List<&2, Bool>, +r: Nat, h: Sn.SGT(Nv.Sigs.of(ds), k, b, 1n+r)) -> DN(ds, k, S.bln(b)):
  def.go(Gh.bod(El.Book.get(ds, k)), ds, k, S.bln(b), r, {==}, Equal.trans(Maybe<&2, Nv.Sig>, Sg.sgm(Gh.bod(El.Book.get(ds, k))), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.fun{Nat.add(S.bln(b), 1n+r)}}, Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Sg.sig.get(ds, k)), h))

# a spine with no argument is the name
def zero.is(-f: Bk.Term, -sg: Nm.Trie<Nv.Sig>, -tn: List<&2, Bool>, -p: Nv.Spine, -k: List<&2, Word(8n)>, -r: Nat, w: Sn.SV<sg, f, tn, p>, e: {p == Nv.Spine.of{k, Nil{}, r} : Nv.Spine}) -> {Bk.Term.Ref{k} == f : Bk.Term}:
  match w:
    case Sn.SV.ref{+k0, +m, eu, eg, ep}:
      Equal.trans(Bk.Term, Bk.Term.Ref{k}, Bk.Term.Ref{k0}, f, Equal.cong(Nv.Spine, Bk.Term, z => Bk.Term.Ref{Sn.pk(z)}, Nv.Spine.of{k, Nil{}, r}, Nv.Spine.of{k0, Nil{}, m}, Equal.trans(Nv.Spine, Nv.Spine.of{k, Nil{}, r}, p, Nv.Spine.of{k0, Nil{}, m}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, r}, e), ep)), eu)
    case Sn.SV.app{+q, +f1, +x1, +k0, +b0, +r0, eu, em, ef, ep}:
      Sn.zero.no({Bk.Term.Ref{k} == f : Bk.Term}, k, r, k0, Cd.Quan.is_dead(q), b0, r0, Equal.trans(Nv.Spine, Nv.Spine.of{k, Nil{}, r}, p, Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k, Nil{}, r}, e), ep))
    case Sn.SV.none{ep}:
      Sn.none.no({Bk.Term.Ref{k} == f : Bk.Term}, k, Nil{}, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, p, Nv.Spine.of{k, Nil{}, r}, Equal.sym(Nv.Spine, p, Nv.Spine.none{}, ep), e))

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

def sa.w1(d: Bool, +f: Bk.Term, +x: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> {4n+Wt.uw(f, ws, Wt.ifw(d, 2n+a, 1n+Wt.uw(x, ws, 2n+a))) == 2n+Wt.uw(f, ws, Wt.ifw(d, 4n+a, 2n+Wt.uw(x, ws, 3n+a))) : Nat}:
  match d:
    case True{}:
      Equal.cong(Nat, Nat, n => 2n+n, 2n+Wt.uw(f, ws, 2n+a), Wt.uw(f, ws, 4n+a), Equal.sym(Nat, Wt.uw(f, ws, 4n+a), 2n+Wt.uw(f, ws, 2n+a), Wt.uw.add(2n, f, ws, 2n+a)))
    case False{}:
      +U = Wt.uw(x, ws, 2n+a)
      Equal.cong(Nat, Nat, n => 2n+n, 2n+Wt.uw(f, ws, 1n+U), Wt.uw(f, ws, 2n+Wt.uw(x, ws, 3n+a)), Equal.trans(Nat, 2n+Wt.uw(f, ws, 1n+U), Wt.uw(f, ws, 3n+U), Wt.uw(f, ws, 2n+Wt.uw(x, ws, 3n+a)),
        Equal.sym(Nat, Wt.uw(f, ws, 3n+U), 2n+Wt.uw(f, ws, 1n+U), Wt.uw.add(2n, f, ws, 1n+U)),
        Equal.cong(Nat, Nat, n => Wt.uw(f, ws, 2n+n), 1n+U, Wt.uw(x, ws, 3n+a), Equal.sym(Nat, Wt.uw(x, ws, 3n+a), 1n+U, Wt.uw.s(x, ws, 2n+a)))))

def SAR(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -u: Bk.Term, -es: Gh.G, -k: List<&2, Word(8n)>, -v: Bk.Term, -rest: List<&2, S.SI>, -fs: List<&2, S.Fr>) -> Data:
  S.Res<ds, kf, S.Cf.sa{u, es, k, v, rest, fs}>

# the first argument runs
def sa0(q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +x: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds),
  +em: {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, +hc: S.CntOk(0n, rest, v)) -> SAR(ds, kf, Bk.Term.App{q, Bk.Term.Ref{k}, x}, es, k, v, rest, fs):
  match q:
    case Bk.Quan.Q0{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(True{}, S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es))
      +VS = Gh.val(Nv.Sigs.of(ds), es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, k, v, rest, fs} : S.Cf}
      +g = Rw.RAW(ds, x, es)
      +s2 = {S.Cf.sp{k, v, Bk.Quan.Q0{}, g, Gh.G.nil{}, rest, es, fs} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, [True{}], kf2)
      +F1 = {Con{Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}, K2} : List<&2, Cd.Frame>}
      +ts = S.agS(rest, Gh.te(es))
      +x0 = El.Term.subst(x, Gh.te(es), 0n)
      +vg = Gh.val(Nv.Sigs.of(ds), g)
      +tt = {Bk.Term.App{Bk.Quan.Q0{}, f, x0} : Bk.Term}
      +B = S.Bo(S.tms(s), kf)
      S3.go.x(ds, kf, s, s2, {==}, (hd, ({==}, Rw.raw.wf(x, ds, es, hs), {==}), hs, hf, hc),
        Pk.kb.pre(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), S.kst(ds, s2, kf), B, K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1),
          (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q0{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), Rk.RS(ds, x, es, F1));
            (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [True{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), Rk.RS(ds, x, es, F1));
              k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
              : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), Rk.RS(ds, x, es, F1)))
            : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1)))),
          Pk.kb.trans(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(vg, F1), S.kst(ds, s2, kf), B,
            Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(vg, F1), Rk.RB(x, es, F1), B, Bd.sp.raw(fs, ds, kf, rest, es, k, [True{}], Sz.sz(x0), 0n, tt, hf, hs, Li.lin([Sz.sz(x0)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.k{4n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, {==}, {==})), Rk.raw.k(x, ds, es, F1, hs)),
            (K.rw(Cd.Val.con{vg, Cd.Val.nil{}}, K2), (1n, {==}), Bd.sp.end(fs, ds, kf, rest, es, k, [True{}], Wd.w(vg), tt, hf, hs, Li.lin([Wd.w(vg), Sz.sz(x0)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{4n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, {==}, (Rk.raw.vb(x, ds, es, hs), {==})))))),
        S3.rv.lift(ds, fs, hf, El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, x0}), S.mw(s), El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, Gh.tm(g)}), S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, z}), x0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), x0, Rw.raw.tm(x, ds, es))), 3n, {==}}), {==}, S.Mid.raw{S.Raws.of{x, es, S.Fr.sl{k, v, Gh.G.nil{}, Bk.Quan.Q0{}, rest, es}, fs, hs, (hd, ({==}, (hs, hc))), hf, Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1),
          (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q0{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), Rk.RS(ds, x, es, F1));
            (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [True{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), Rk.RS(ds, x, es, F1));
              k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
              : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), Rk.RS(ds, x, es, F1)))
            : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1)))))}})
    case Bk.Quan.Q1{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(False{}, S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es))
      +VS = Gh.val(Nv.Sigs.of(ds), es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, k, v, rest, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, Bk.Quan.Q1{}, rest, es}, fs}} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, [False{}], kf2)
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf), 0n, Bd.bz(ds, s, s2, kf),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q1{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, {==}, Con{El.Arg{Bk.Quan.Q1{}, El.Term.subst(x, Gh.te(es), 0n)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          Equal.cong(Nat, Nat, n1 => 4n+n1, 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw(x, Wt.gws(es), 4n+b), Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b)))), {==}, S.Mid.goes{Ca.goes.kr(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q1{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))))}}
    case Bk.Quan.Q2{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +oA = Sn.AO(False{}, S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es))
      +VS = Gh.val(Nv.Sigs.of(ds), es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, k, v, rest, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, Bk.Quan.Q2{}, rest, es}, fs}} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, [False{}], kf2)
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf), 0n, Bd.bz(ds, s, s2, kf),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q2{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, {==}, Con{El.Arg{Bk.Quan.Q2{}, El.Term.subst(x, Gh.te(es), 0n)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          Equal.cong(Nat, Nat, n1 => 4n+n1, 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw(x, Wt.gws(es), 4n+b), Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b)))), {==}, S.Mid.goes{Ca.goes.kr(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q2{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), [False{}], ao.spd(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, k, Nil{}, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), VS, K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))))}}

def sa0.f(+k: List<&2, Word(8n)>, +f: Bk.Term, e: {Bk.Term.Ref{k} == f : Bk.Term}, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +x: Bk.Term, +es: Gh.G, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds),
  em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}, +hc: S.CntOk(0n, rest, v)) -> SAR(ds, kf, Bk.Term.App{q, f, x}, es, k, v, rest, fs):
  +e2 = {Equal.sym(Bk.Term, Bk.Term.Ref{k}, f, e) : {f == Bk.Term.Ref{k} : Bk.Term}}
  %Equal.sym(Bk.Term, f, Bk.Term.Ref{k}, e2) : SAR(ds, kf, Bk.Term.App{q, _, x}, es, k, v, rest, fs)
  sa0(q, ds, kf, x, es, k, v, rest, fs, hd, hs, hf,
    (%e2 : {Nv.Call.mode(El.Term.takes(El.Term.head(_)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}; em : {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}), r,
    (%e2 : {S.spn(S.xo(Nv.Sigs.of(ds), _, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}; ef : {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}), hc)

def cnt.p(+j: Nat, +n: Nat, -v: Bk.Term, h: S.Few(1n+Nat.add(j, n), v)) -> S.Few(Nat.add(j, 1n+n), v):
  %Equal.sym(Nat, Nat.add(j, 1n+n), 1n+Nat.add(j, n), K.add_succ(j, n)) : S.Few(_, v)
  h

# the spine App q f x runs its arguments
def sa.app(b: List<&2, Bool>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds),
  +em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, +r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}, hc: S.CntOk(S.bln(b), rest, v)) -> SAR(ds, kf, Bk.Term.App{q, f, x}, es, k, v, rest, fs):
  match b:
    case Nil{}:
      sa0.f(k, f, zero.is(f, Nv.Sigs.of(ds), Gh.tns(es), S.spn(S.xo(Nv.Sigs.of(ds), f, es)), k, 1n+r, Sn.sv(f, Nv.Sigs.of(ds), Gh.tns(es)), ef), q, ds, kf, x, es, v, rest, fs, hd, hs, hf, em, r, ef, hc)
    case Con{+d0, +b0}:
      +t = El.Term.spine(S.agS(Con{S.SI{q, x}, rest}, Gh.te(es)), El.Term.subst(f, Gh.te(es), 0n))
      +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, fs} : S.Cf}
      +s2 = {S.Cf.sa{f, es, k, v, Con{S.SI{q, x}, rest}, fs} : S.Cf}
      +d = Cd.Quan.is_dead(q)
      +of = S.xo(Nv.Sigs.of(ds), f, es)
      +ox = S.xo(Nv.Sigs.of(ds), x, es)
      +oA = Sn.AO(d, of, ox)
      +VS = Gh.val(Nv.Sigs.of(ds), es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +B = {Con{d0, b0} : List<&2, Bool>}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, Con{d, B}, kf2)
      S.Res.go{s2, {==}, (hd, hs, hf, (d0, b0, 1n+r, ef, cnt.p(S.bln(b0), S.sln(rest), v, hc))), 0n, Bd.bz(ds, s, s2, kf),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), Con{d, B}, ao.spd(of, ox, d, k, B, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            (%Equal.sym(List<&2, Bool>, S.spd(S.spn(of)), B, Equal.cong(Nv.Spine, List<&2, Bool>, z => S.spd(z), S.spn(of), Nv.Spine.of{k, B, 1n+r}, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), K2), N.St(S.ac(of), S.xe(of, VS), Con{WF(Nv.Spine.next(), d, ox, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, Con{d, _}, kf2)}));
              k.a1(of, ox, d, Nv.Book.code(ds), VS, K2, k, d0, b0, r, ef)
              : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), K2), S.kst(ds, s2, kf)))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        S3.rv.lift(ds, fs, hf, t, S.mw(s), t, S.mw(s2), Cx.Pg.same{{==}, 1n, sa.w1(Cd.Quan.is_dead(q), f, x, Wt.gws(es), S.spw(rest, Wt.gws(es), S.fw(fs)))}), {==}, S.Mid.goes{Ca.goes.kr(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(_)), kf2)), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(oA)), Con{d, B}, ao.spd(of, ox, d, k, B, r, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, _, kf2)), S.kst(ds, s2, kf));
            (%Equal.sym(List<&2, Bool>, S.spd(S.spn(of)), B, Equal.cong(Nv.Spine, List<&2, Bool>, z => S.spd(z), S.spn(of), Nv.Spine.of{k, B, 1n+r}, ef)) : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), K2), N.St(S.ac(of), S.xe(of, VS), Con{WF(Nv.Spine.next(), d, ox, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, Con{d, _}, kf2)}));
              k.a1(of, ox, d, Nv.Book.code(ds), VS, K2, k, d0, b0, r, ef)
              : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), K2), S.kst(ds, s2, kf)))
            : K.KR1(Nv.Book.code(ds), N.St(S.ac(oA), S.xe(oA, VS), S.spf(Nv.Sigs.of(ds), rest, es, k, S.spd(S.spn(oA)), kf2)), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))))}}

def tl(b: List<&2, Bool>) -> List<&2, Bool>:
  match b:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def sa.go(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -u: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), -p: Nv.Spine, w: Sn.SV<Nv.Sigs.of(ds), u, Gh.tns(es), p>,
  -d: Bool, -b: List<&2, Bool>, -r: Nat, +e: {p == Nv.Spine.of{k, Con{d, b}, r} : Nv.Spine}, hc: S.CntOk(S.bln(b), rest, v)) -> SAR(ds, kf, u, es, k, v, rest, fs):
  match w:
    case Sn.SV.app{+q, +f, +x, +k0, +b0, +r0, eu, em, ef, ep}:
      %eu : SAR(ds, kf, _, es, k, v, rest, fs)
      +e1 = {Equal.trans(Nv.Spine, Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0}, p, Nv.Spine.of{k, Con{d, b}, r}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0}, ep), e) : {Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0} == Nv.Spine.of{k, Con{d, b}, r} : Nv.Spine}}
      +ek = {Equal.cong(Nv.Spine, List<&2, Word(8n)>, z => Sn.pk(z), Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0}, Nv.Spine.of{k, Con{d, b}, r}, e1) : {k0 == k : List<&2, Word(8n)>}}
      +en = {Equal.cong(Nv.Spine, List<&2, Bool>, z => tl(Sn.pl(z)), Nv.Spine.of{k0, Con{Cd.Quan.is_dead(q), b0}, r0}, Nv.Spine.of{k, Con{d, b}, r}, e1) : {b0 == b : List<&2, Bool>}}
      sa.app(b0, ds, kf, q, f, x, es, k, v, rest, fs, hd, hs, hf, em, r0, (%ek : {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{_, b0, 1n+r0} : Nv.Spine}; ef : {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, b0, 1n+r0} : Nv.Spine}),
        (%Equal.sym(List<&2, Bool>, b0, b, en) : S.CntOk(S.bln(_), rest, v); hc : S.CntOk(S.bln(b0), rest, v)))
    case Sn.SV.ref{+k0, +m, eu, eg, ep}:
      Sn.zero.no(SAR(ds, kf, u, es, k, v, rest, fs), k0, m, k, d, b, r, Equal.trans(Nv.Spine, Nv.Spine.of{k0, Nil{}, m}, p, Nv.Spine.of{k, Con{d, b}, r}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k0, Nil{}, m}, ep), e))
    case Sn.SV.none{ep}:
      Sn.none.no(SAR(ds, kf, u, es, k, v, rest, fs), k, Con{d, b}, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, p, Nv.Spine.of{k, Con{d, b}, r}, Equal.sym(Nv.Spine, p, Nv.Spine.none{}, ep), e))

# the arguments of the spine u run
def sa(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +u: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), h: S.SaOk(Nv.Sigs.of(ds), u, es, k, rest, v)) ->
  SAR(ds, kf, u, es, k, v, rest, fs):
  (+d, +b, +r, e, hc) = h
  sa.go(ds, kf, u, es, k, v, rest, fs, hd, hs, hf, S.spn(S.xo(Nv.Sigs.of(ds), u, es)), Sn.sv(u, Nv.Sigs.of(ds), Gh.tns(es)), d, b, r, e, hc)
