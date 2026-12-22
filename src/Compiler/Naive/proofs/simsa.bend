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
import ./state2.bend as S2
import ./state3.bend as S3
import ./spine.bend as Sn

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

# the code of a call of a def starts, with two arguments or more
def k.sp1(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +n: Nat, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, 1n+n, 1n+r} : Nv.Spine}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs),
    N.St(S.ac(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Nv.Spine.next(dead), dead, ox, vs), Con{Cd.Frame{Nv.Spine.call(2n+n, k), Cd.Val.nil{}}, fs}})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +X = Nv.Code.pick(dead, cx, rx)
      +F1 = {Con{Cd.Frame{Nv.Spine.call(2n+n, k), Cd.Val.nil{}}, fs} : List<&2, Cd.Frame>}
      +c1 = Nv.Code.wait(sx, sf, Nv.Code.then(Nv.Spine.next(dead), X), af)
      +E1 = P.en1(P.pick(Nv.Mask.or(sf, sx), vs))
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 1n+n, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(dead), X), P.en1(P.pick(sx, vs))}, F1}))
      K.kr.trans2(kd, N.St(Cd.Code.push{Nv.Spine.call(2n+n, k), Nil{}, c1}, E1, fs), N.St(c1, E1, F1), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(dead), X), P.en1(P.pick(sx, vs))}, F1}), (1n, {==}),
        P.wait.run2(sx, sf, Nv.Code.then(Nv.Spine.next(dead), X), af, kd, vs, F1))

# the code of the arguments, with more than one
def k.a1(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +n: Nat, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, 1n+n, 1n+r} : Nv.Spine}) ->
  K.KR1(kd, N.St(S.ac(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.ac(of), P.en1(P.pick(N.ms(of), vs)), Con{WF(Nv.Spine.next(dead), dead, ox, vs), fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +X = Nv.Code.pick(dead, cx, rx)
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 1n+n, 1n+r}, e) : K.KR1(kd, N.St(S.ac(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), N.St(af, P.en1(P.pick(sf, vs)), Con{Cd.Frame{Nv.Code.then(Nv.Spine.next(dead), X), P.en1(P.pick(sx, vs))}, fs}))
      P.wait.run2(sx, sf, Nv.Code.then(Nv.Spine.next(dead), X), af, kd, vs, fs)

# the code of a call of a def starts, with one argument
def k.sp0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Cd.Code.app{dead, Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{Cd.Code.app{dead, Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 0n, 1n+r}, e) : K.KR1(kd, N.St(Nv.Out.code(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{Cd.Code.app{dead, Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# the code of the arguments, with one
def k.a0(of: Nv.Out, ox: Nv.Out, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, -r: Nat, e: {S.spn(of) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}, hs: {N.ms(of) == Nil{} : List<&2, Bool>}) ->
  K.KR1(kd, N.St(S.ac(Sn.AO(dead, of, ox)), P.en1(P.pick(N.ms(Sn.AO(dead, of, ox)), vs)), fs), N.St(S.xc(dead, ox), P.en1(P.pick(N.ms(ox), vs)), Con{Cd.Frame{Nv.Spine.first(dead), Cd.Val.nil{}}, fs})):
  match of ox:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      +T = N.St(Nv.Code.pick(dead, cx, rx), P.en1(P.pick(sx, vs)), Con{Cd.Frame{Nv.Spine.first(dead), Cd.Val.nil{}}, fs})
      %Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 0n, 1n+r}, e) : K.KR1(kd, N.St(S.ac(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), P.en1(P.pick(N.ms(Sn.AO(dead, Nv.Out{sf, cf, rf, af, _}, Nv.Out{sx, cx, rx, ax, px})), vs)), fs), T)
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hs) : K.KR1(kd, N.St(Cd.Code.push{Nv.Spine.first(dead), Nil{}, Nv.Code.pick(dead, cx, rx)}, P.en1(P.pick(Nv.Mask.or(_, sx), vs)), fs), T)
      (0n, {==})

# The def of a spine
# ------------------

def lam.pos(a: Maybe<&2, Nat>) -> {Ar.few(Nv.Arity.lam(a), 0n) == True{} : Bool}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

def prj.pos(a: Maybe<&2, Nat>) -> {Ar.few(Nv.Arity.prj(a), 0n) == True{} : Bool}:
  match a:
    case Some{0n}:
      {==}
    case Some{1n}:
      {==}
    case Some{2n+_}:
      {==}
    case None{}:
      {==}

def mat.pos(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> {Ar.few(Nv.Arity.mat(a, b), 0n) == True{} : Bool}:
  match a b:
    case Some{_} Some{0n}:
      {==}
    case Some{_} Some{1n+_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{0n}:
      {==}
    case None{} Some{1n+_}:
      {==}
    case None{} None{}:
      {==}

def ar.pos(v: Bk.Term, h: {El.Term.takes(v) == True{} : Bool}) -> {Ar.few(Nv.Term.arity(v), 0n) == True{} : Bool}:
  match v:
    case Bk.Term.Lam{_, b}:
      lam.pos(Nv.Term.arity(b))
    case Bk.Term.Prj{h1}:
      prj.pos(Nv.Term.arity(h1))
    case Bk.Term.Mat{_, a, b}:
      mat.pos(Nv.Term.arity(a), Nv.Term.arity(b))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Var{z0}), 0n) == True{} : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Ref{z0}), 0n) == True{} : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Ann{z0, z1}), 0n) == True{} : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Let{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Typ{z0}), 0n) == True{} : Bool}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Min{z0, z1}), 0n) == True{} : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.All{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.App{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Sig{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Tup{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Enu{z0}), 0n) == True{} : Bool}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Lab{z0}), 0n) == True{} : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Eql{z0, z1, z2}), 0n) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Rfl{}), 0n) == True{} : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Ar.few(Nv.Term.arity(Bk.Term.Rwt{z0, z1, z2}), 0n) == True{} : Bool}, h)

def sg.fun(g: Nv.Sig) -> Bool:
  match g:
    case Nv.Sig.fun{_}:
      True{}
    case Nv.Sig.run{}:
      False{}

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

def add.zero.l(n: Nat, -r: Nat, e: {1n == 1n+Nat.add(n, r) : Nat}) -> {0n == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.ff({0n == 1n+p : Nat}, Equal.cong(Nat, Bool, m => Nat.is_lt(1n, m), 1n, 2n+Nat.add(p, r), e))

# n is less than the arity
def few.of(a: Maybe<&2, Nat>, +n: Nat, +r: Nat, ha: {Ar.few(a, 0n) == True{} : Bool}, e: {Some{Nv.Sig.of(True{}, a)} == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> {Ar.few(a, n) == True{} : Bool}:
  match a:
    case Some{1n++m}:
      %Equal.sym(Nat, 1n+m, 1n+Nat.add(n, r), Equal.trans(Nat, 1n+m, Nat.add(n, 1n+r), 1n+Nat.add(n, r), Equal.cong(Maybe<&2, Nv.Sig>, Nat, g => sg.n(g), Some{Nv.Sig.fun{1n+m}}, Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, e), K.add_succ(n, r))) : {Nat.is_lt(n, _) == True{} : Bool}
      lt.self(n, r)
    case Some{0n}:
      K.ff({Nat.is_lt(n, 0n) == True{} : Bool}, ha)
    case None{}:
      {==}

def DN(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -n: Nat) -> Data:
  Sigma<&2, &2, Bk.Term, v => K.P2(S.DefOk(ds, k, v), {Ar.few(Nv.Term.arity(v), n) == True{} : Bool})>

def def.tk(tk: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat, +r: Nat, +v: Bk.Term, eb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +et: {El.Term.takes(v) == tk : Bool}, +e: {Some{Nv.Sig.of(tk, Nv.Term.arity(v))} == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> DN(ds, k, n):
  match tk:
    case True{}:
      (v, (eb, et), few.of(Nv.Term.arity(v), n, r, ar.pos(v, et), e))
    case False{}:
      K.ff(DN(ds, k, n), Equal.cong(Maybe<&2, Nv.Sig>, Bool, g => sg.is(g), Some{Nv.Sig.run{}}, Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, e))

def def.go(m: Maybe<Bk.Term>, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +n: Nat, +r: Nat, eb: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, e: {Sg.sgm(m) == Some{Nv.Sig.fun{Nat.add(n, 1n+r)}} : Maybe<&2, Nv.Sig>}) -> DN(ds, k, n):
  match m:
    case Some{+v}:
      def.tk(El.Term.takes(v), ds, k, n, r, v, eb, {==}, e)
    case None{}:
      K.ff(DN(ds, k, n), Equal.cong(Maybe<&2, Nv.Sig>, Bool, g => sg.is(g), None{}, Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, e))

# the def of a spine that takes more arguments
def def.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: Nat, +r: Nat, h: Sn.SGT(Nv.Sigs.of(ds), k, n, 1n+r)) -> DN(ds, k, n):
  def.go(Gh.bod(El.Book.get(ds, k)), ds, k, n, r, {==}, Equal.trans(Maybe<&2, Nv.Sig>, Sg.sgm(Gh.bod(El.Book.get(ds, k))), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.fun{Nat.add(n, 1n+r)}}, Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Sg.sig.get(ds, k)), h))

# a spine with no argument is the name
def zero.is(-f: Bk.Term, -sg: Nm.Trie<Nv.Sig>, -tn: List<&2, Bool>, -p: Nv.Spine, -k: List<&2, Word(8n)>, -r: Nat, w: Sn.SV<sg, f, tn, p>, e: {p == Nv.Spine.of{k, 0n, r} : Nv.Spine}) -> {Bk.Term.Ref{k} == f : Bk.Term}:
  match w:
    case Sn.SV.ref{+k0, +m, eu, eg, ep}:
      Equal.trans(Bk.Term, Bk.Term.Ref{k}, Bk.Term.Ref{k0}, f, Equal.cong(Nv.Spine, Bk.Term, z => Bk.Term.Ref{Sn.pk(z)}, Nv.Spine.of{k, 0n, r}, Nv.Spine.of{k0, 0n, m}, Equal.trans(Nv.Spine, Nv.Spine.of{k, 0n, r}, p, Nv.Spine.of{k0, 0n, m}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 0n, r}, e), ep)), eu)
    case Sn.SV.app{+q, +f1, +x1, +k0, +n0, +r0, eu, em, ef, ep}:
      Sn.zero.no({Bk.Term.Ref{k} == f : Bk.Term}, k, r, k0, n0, r0, Equal.trans(Nv.Spine, Nv.Spine.of{k, 0n, r}, p, Nv.Spine.of{k0, 1n+n0, r0}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k, 0n, r}, e), ep))
    case Sn.SV.none{ep}:
      Sn.none.no({Bk.Term.Ref{k} == f : Bk.Term}, k, 0n, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, p, Nv.Spine.of{k, 0n, r}, Equal.sym(Nv.Spine, p, Nv.Spine.none{}, ep), e))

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

def SAR(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -u: Bk.Term, -es: Gh.G, -k: List<&2, Word(8n)>, -v: Bk.Term, -rest: List<&2, S.SI>, -n: Nat, -fs: List<&2, S.Fr>) -> Data:
  S.Res<ds, kf, S.Cf.sa{u, es, k, v, rest, n, fs}>

# the first argument runs
def sa0(q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +x: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds),
  +em: {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}, +hc: S.CntOk(0n, rest, n, v)) -> SAR(ds, kf, Bk.Term.App{q, Bk.Term.Ref{k}, x}, es, k, v, rest, n, fs):
  match q:
    case Bk.Quan.Q0{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, k, v, rest, n, fs} : S.Cf}
      +g = Rw.RAW(ds, x, es)
      +s2 = {S.Cf.sp{k, v, Bk.Quan.Q0{}, g, Gh.G.nil{}, rest, es, n, fs} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, n, S.kfs(Nv.Sigs.of(ds), fs, kf))
      +F1 = {Con{Cd.Frame{Nv.Spine.first(True{}), Cd.Val.nil{}}, K2} : List<&2, Cd.Frame>}
      +ts = S.agS(rest, Gh.te(es))
      +x0 = El.Term.subst(x, Gh.te(es), 0n)
      S.Res.go{s2, {==}, (hd, ({==}, Rw.raw.wf(x, ds, es, hs), {==}), hs, hf, hc),
        K.kr.trans1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), Rk.RS(ds, x, es, F1), S.kst(Nv.Sigs.of(ds), s2, kf),
          (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q0{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, Gh.val(Nv.Sigs.of(ds), es)), K2), Rk.RS(ds, x, es, F1));
            k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), Rk.RS(ds, x, es, F1))),
          K.kr.of1(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), S.kst(Nv.Sigs.of(ds), s2, kf), K.kr.trans1(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), S.kst(Nv.Sigs.of(ds), s2, kf), Rk.raw.k(x, ds, es, F1), (3n, {==})))),
        S3.rv.lift(ds, fs, hf, El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, x0}), S.mw(s), El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, Gh.tm(g)}), S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, f, z}), x0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), x0, Rw.raw.tm(x, ds, es))), 3n, {==}})}
    case Bk.Quan.Q1{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, k, v, rest, n, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, Bk.Quan.Q1{}, rest, es, n}, fs}} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, n, S.kfs(Nv.Sigs.of(ds), fs, kf))
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q1{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, Gh.val(Nv.Sigs.of(ds), es)), K2), S.kst(Nv.Sigs.of(ds), s2, kf));
          k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), S.kst(Nv.Sigs.of(ds), s2, kf))),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, S2.cnt.few(0n, rest, n, v, hc), Con{El.Arg{Bk.Quan.Q1{}, El.Term.subst(x, Gh.te(es), 0n)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          Equal.cong(Nat, Nat, n1 => 4n+n1, 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw(x, Wt.gws(es), 4n+b), Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b))))}
    case Bk.Quan.Q2{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.sa{Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, k, v, rest, n, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.sl{k, v, Gh.G.nil{}, Bk.Quan.Q2{}, rest, es, n}, fs}} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, n, S.kfs(Nv.Sigs.of(ds), fs, kf))
      +b = S.spw(rest, Wt.gws(es), S.fw(fs))
      S.Res.go{s2, {==}, (hs, ({==}, hd, {==}, hs, hc), hf),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q2{}, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, Gh.val(Nv.Sigs.of(ds), es)), K2), S.kst(Nv.Sigs.of(ds), s2, kf));
          k.a0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), K2, k, r, ef, ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), S.kst(Nv.Sigs.of(ds), s2, kf))),
        S3.rv.push(ds, fs, hf, k, v, Gh.G.nil{}, hd, {==}, S2.cnt.few(0n, rest, n, v, hc), Con{El.Arg{Bk.Quan.Q2{}, El.Term.subst(x, Gh.te(es), 0n)}, S.agS(rest, Gh.te(es))}, S.mw(s), S.mw(s2), 3n,
          Equal.cong(Nat, Nat, n1 => 4n+n1, 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw(x, Wt.gws(es), 4n+b), Equal.sym(Nat, Wt.uw(x, Wt.gws(es), 4n+b), 2n+Wt.uw(x, Wt.gws(es), 2n+b), Wt.uw.add(2n, x, Wt.gws(es), 2n+b))))}

def sa0.f(+k: List<&2, Word(8n)>, +f: Bk.Term, e: {Bk.Term.Ref{k} == f : Bk.Term}, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +x: Bk.Term, +es: Gh.G, +v: Bk.Term, +rest: List<&2, S.SI>, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds),
  em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}, +hc: S.CntOk(0n, rest, n, v)) -> SAR(ds, kf, Bk.Term.App{q, f, x}, es, k, v, rest, n, fs):
  +e2 = {Equal.sym(Bk.Term, Bk.Term.Ref{k}, f, e) : {f == Bk.Term.Ref{k} : Bk.Term}}
  %Equal.sym(Bk.Term, f, Bk.Term.Ref{k}, e2) : SAR(ds, kf, Bk.Term.App{q, _, x}, es, k, v, rest, n, fs)
  sa0(q, ds, kf, x, es, k, v, rest, n, fs, hd, hs, hf,
    (%e2 : {Nv.Call.mode(El.Term.takes(El.Term.head(_)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}; em : {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}), r,
    (%e2 : {S.spn(S.xo(Nv.Sigs.of(ds), _, es)) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}; ef : {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, 0n, 1n+r} : Nv.Spine}), hc)

# the spine App q f x runs its arguments
def sa.app(i: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds),
  +em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, +r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, i, 1n+r} : Nv.Spine}, hc: S.CntOk(i, rest, n, v)) -> SAR(ds, kf, Bk.Term.App{q, f, x}, es, k, v, rest, n, fs):
  match i:
    case 0n:
      sa0.f(k, f, zero.is(f, Nv.Sigs.of(ds), Gh.tns(es), S.spn(S.xo(Nv.Sigs.of(ds), f, es)), k, 1n+r, Sn.sv(f, Nv.Sigs.of(ds), Gh.tns(es)), ef), q, ds, kf, x, es, v, rest, n, fs, hd, hs, hf, em, r, ef, hc)
    case 1n++j:
      (ec, fw) = hc
      +t = El.Term.spine(S.agS(Con{S.SI{q, x}, rest}, Gh.te(es)), El.Term.subst(f, Gh.te(es), 0n))
      +s = {S.Cf.sa{Bk.Term.App{q, f, x}, es, k, v, rest, n, fs} : S.Cf}
      +s2 = {S.Cf.sa{f, es, k, v, Con{S.SI{q, x}, rest}, n, fs} : S.Cf}
      +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, n, S.kfs(Nv.Sigs.of(ds), fs, kf))
      S.Res.go{s2, {==}, (hd, hs, hf, (j, (1n+r, ef), (Equal.trans(Nat, Nat.add(j, 1n+S.sln(rest)), 1n+Nat.add(j, S.sln(rest)), n, K.add_succ(j, S.sln(rest)), ec), fw))),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), N.St(S.ac(_), S.xe(_, Gh.val(Nv.Sigs.of(ds), es)), K2), S.kst(Nv.Sigs.of(ds), s2, kf));
          k.a1(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), Cd.Quan.is_dead(q), Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), K2, k, j, r, ef) : K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), S.kst(Nv.Sigs.of(ds), s2, kf))),
        S3.rv.lift(ds, fs, hf, t, S.mw(s), t, S.mw(s2), Cx.Pg.same{{==}, 1n, sa.w1(Cd.Quan.is_dead(q), f, x, Wt.gws(es), S.spw(rest, Wt.gws(es), S.fw(fs)))})}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def sa.no(-X: Type, -k: List<&2, Word(8n)>, -i: Nat, -r: Nat, -m: Nat, -k0: List<&2, Word(8n)>, -p: Nv.Spine, e: {p == Nv.Spine.of{k, 1n+i, r} : Nv.Spine}, ep: {p == Nv.Spine.of{k0, 0n, m} : Nv.Spine}) -> X:
  Sn.zero.no(X, k0, m, k, i, r, Equal.trans(Nv.Spine, Nv.Spine.of{k0, 0n, m}, p, Nv.Spine.of{k, 1n+i, r}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k0, 0n, m}, ep), e))

def sa.go(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -u: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), -p: Nv.Spine, w: Sn.SV<Nv.Sigs.of(ds), u, Gh.tns(es), p>,
  -i: Nat, -r: Nat, +e: {p == Nv.Spine.of{k, 1n+i, r} : Nv.Spine}, hc: S.CntOk(i, rest, n, v)) -> SAR(ds, kf, u, es, k, v, rest, n, fs):
  match w:
    case Sn.SV.app{+q, +f, +x, +k0, +n0, +r0, eu, em, ef, ep}:
      %eu : SAR(ds, kf, _, es, k, v, rest, n, fs)
      +e1 = {Equal.trans(Nv.Spine, Nv.Spine.of{k0, 1n+n0, r0}, p, Nv.Spine.of{k, 1n+i, r}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k0, 1n+n0, r0}, ep), e) : {Nv.Spine.of{k0, 1n+n0, r0} == Nv.Spine.of{k, 1n+i, r} : Nv.Spine}}
      +ek = {Equal.cong(Nv.Spine, List<&2, Word(8n)>, z => Sn.pk(z), Nv.Spine.of{k0, 1n+n0, r0}, Nv.Spine.of{k, 1n+i, r}, e1) : {k0 == k : List<&2, Word(8n)>}}
      +en = {Equal.cong(Nv.Spine, Nat, z => pred(Sn.pn(z)), Nv.Spine.of{k0, 1n+n0, r0}, Nv.Spine.of{k, 1n+i, r}, e1) : {n0 == i : Nat}}
      sa.app(n0, ds, kf, q, f, x, es, k, v, rest, n, fs, hd, hs, hf, em, r0, (%ek : {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{_, n0, 1n+r0} : Nv.Spine}; ef : {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, n0, 1n+r0} : Nv.Spine}),
        (%Equal.sym(Nat, n0, i, en) : S.CntOk(_, rest, n, v); hc : S.CntOk(n0, rest, n, v)))
    case Sn.SV.ref{+k0, +m, eu, eg, ep}:
      sa.no(SAR(ds, kf, u, es, k, v, rest, n, fs), k, i, r, m, k0, p, e, ep)
    case Sn.SV.none{ep}:
      Sn.none.no(SAR(ds, kf, u, es, k, v, rest, n, fs), k, 1n+i, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, p, Nv.Spine.of{k, 1n+i, r}, Equal.sym(Nv.Spine, p, Nv.Spine.none{}, ep), e))

# the arguments of the spine u run
def sa(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +u: Bk.Term, +es: Gh.G, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest: List<&2, S.SI>, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), +i: Nat, h: S.SaOk(Nv.Sigs.of(ds), u, es, k, i), +hc: S.CntOk(i, rest, n, v)) ->
  SAR(ds, kf, u, es, k, v, rest, n, fs):
  (+r, e) = h
  sa.go(ds, kf, u, es, k, v, rest, n, fs, hd, hs, hf, S.spn(S.xo(Nv.Sigs.of(ds), u, es)), Sn.sv(u, Nv.Sigs.of(ds), Gh.tns(es)), i, r, e, hc)
