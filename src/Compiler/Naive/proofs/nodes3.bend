# Naive: what the code of a match on a constructor does
# =====================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./vals.bend as V
import ./ops.bend as O
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes2.bend as M

# Lists of fields
# ---------------

# the values of L before the list r
def fds(L: List<&2, Cd.Val>, r: Cd.Val) -> Cd.Val:
  match L:
    case Nil{}:
      r
    case Con{w, ws}:
      Cd.Val.con{w, fds(ws, r)}

def ra(L: List<&2, Cd.Val>, W: List<&2, Cd.Val>) -> List<&2, Cd.Val>:
  match L:
    case Nil{}:
      W
    case Con{w, ws}:
      ra(ws, Con{w, W})

def rb_ra(L: List<&2, Cd.Val>, +W: List<&2, Cd.Val>, +r: Cd.Val) -> {O.rb(ra(L, W), r) == O.rb(W, fds(L, r)) : Cd.Val}:
  match L:
    case Nil{}:
      {==}
    case Con{+w, +ws}:
      rb_ra(ws, Con{w, W}, r)

def app_nil(X: Cd.Val, +w: Cd.Val) -> {Cd.Val.append(Cd.Val.snoc(X, w), Cd.Val.nil{}) == Cd.Val.snoc(X, w) : Cd.Val}:
  match X:
    case Cd.Val.con{+a, +b}:
      Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{a, z}, Cd.Val.append(Cd.Val.snoc(b, w), Cd.Val.nil{}), Cd.Val.snoc(b, w), app_nil(b, w))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def app_snoc(X: Cd.Val, +w: Cd.Val, +r: Cd.Val) -> {Cd.Val.append(Cd.Val.snoc(X, w), r) == Cd.Val.append(X, Cd.Val.con{w, r}) : Cd.Val}:
  match X:
    case Cd.Val.con{+a, +b}:
      Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{a, z}, Cd.Val.append(Cd.Val.snoc(b, w), r), Cd.Val.append(b, Cd.Val.con{w, r}), app_snoc(b, w, r))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def app_snocs(L: List<&2, Cd.Val>, +X: Cd.Val, h: {Cd.Val.append(X, Cd.Val.nil{}) == X : Cd.Val}) ->
  {Cd.Val.append(X, fds(L, Cd.Val.nil{})) == V.snocs(L, X) : Cd.Val}:
  match L:
    case Nil{}:
      h
    case Con{+w, +ws}:
      Equal.trans(Cd.Val, Cd.Val.append(X, Cd.Val.con{w, fds(ws, Cd.Val.nil{})}), Cd.Val.append(Cd.Val.snoc(X, w), fds(ws, Cd.Val.nil{})), V.snocs(ws, Cd.Val.snoc(X, w)),
        Equal.sym(Cd.Val, Cd.Val.append(Cd.Val.snoc(X, w), fds(ws, Cd.Val.nil{})), Cd.Val.append(X, Cd.Val.con{w, fds(ws, Cd.Val.nil{})}), app_snoc(X, w, fds(ws, Cd.Val.nil{}))),
        app_snocs(ws, Cd.Val.snoc(X, w), app_nil(X, w)))

def llen(L: List<&2, Cd.Val>) -> Nat:
  match L:
    case Nil{}:
      0n
    case Con{_, ws}:
      1n+llen(ws)

def ats.from(L: List<&2, Cd.Val>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +i: Nat, +xs: List<&2, Cd.Atom>, +W: List<&2, Cd.Val>,
  +hn: {V.len(X) == i : Nat}, hw: O.Ats(xs, kd, X, W)) ->
  O.Ats(Nv.Atoms.from(llen(L), i, xs), kd, V.snocs(L, X), ra(L, W)):
  match L:
    case Nil{}:
      hw
    case Con{+w, +ws}:
      ats.from(ws, kd, Cd.Val.snoc(X, w), 1n+i, Con{Cd.Atom.loc{i}, xs}, Con{w, W}, V.len.snoc2(X, w, i, hn),
        (V.at.new2(X, w, i, hn), O.ats.old(xs, kd, X, W, w, hw)))

def len.snocs(L: List<&2, Cd.Val>, +X: Cd.Val, +i: Nat, hn: {V.len(X) == i : Nat}) -> {V.len(V.snocs(L, X)) == Nat.add(i, llen(L)) : Nat}:
  match L:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add_zero(i)) : {V.len(X) == _ : Nat}
      hn
    case Con{+w, +ws}:
      %Equal.sym(Nat, Nat.add(i, 1n+llen(ws)), 1n+Nat.add(i, llen(ws)), K.add_succ(i, llen(ws))) : {V.len(V.snocs(ws, Cd.Val.snoc(X, w))) == _ : Nat}
      len.snocs(ws, Cd.Val.snoc(X, w), 1n+i, V.len.snoc2(X, w, i, hn))

# The case of a constructor
# -------------------------

def case.env(Z: Cd.Val, E: Cd.Val, +pr: Cd.Val, +r: Cd.Val) -> Cd.Val:
  Cd.Val.con{E, Cd.Val.con{Cd.Val.con{pr, r}, Cd.Val.con{Z, Cd.Val.con{pr, Cd.Val.con{r, Cd.Val.nil{}}}}}}

def case.if(hit: Bool, +vs: Maybe<&2, Cd.Val>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>) -> Cd.Step:
  Cd.Step.case.if(hit, vs, h, m, X, fs)

def case.lab(rq: Bk.Quan, +j: List<&2, Word(8n)>, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>, hd: {Cd.Quan.is_dead(rq) == False{} : Bool}) ->
  {Cd.Step.case(Cd.Val.tup{rq, Cd.Val.lab{j}, b}, k, n, h, m, X, fs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, X, fs) : Cd.Step}:
  match rq:
    case Bk.Quan.Q0{}:
      K.ft({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.lab{j}, b}, k, n, h, m, X, fs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, X, fs) : Cd.Step}, hd)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the codes of the two branches
def case.c1(me: Maybe<&2, List<&2, Word(8n)>>, +n: Nat, +t: Bool, +rest: List<&2, Nv.Pend>, sh: List<&2, Bool>, ch: Cd.Code, sm: List<&2, Bool>) -> Cd.Code:
  Nv.Mat.case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch)

def case.c2(me: Maybe<&2, List<&2, Word(8n)>>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +sm: List<&2, Bool>, cm: Cd.Code) -> Cd.Code:
  Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, Con{Nv.Pend.two{t}, rest}, Nv.Atom.p(), cm)

def case.tr(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, o: Nv.Ops, +t: Bool, +rest: List<&2, Nv.Pend>, +n: Nat, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>,
  +kd: List<&2, Cd.Def>, +X: Cd.Val, +R: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, h: O.Tr(kd, X, X, o, R),
  he: {Cd.Atom.val(kd, X, Nv.Atom.e()) == Some{P.pick(Nv.Mask.or(sh, sm), vs)} : Maybe<&2, Cd.Val>}, hz: {Cd.Atom.val(kd, X, Nv.Atom.all()) == Some{Z} : Maybe<&2, Cd.Val>}) ->
  K.KR(kd, N.St(Nv.Mat.case.code(me, o, sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch), X, fs), N.St(ch, N.en2(Z, P.pick(sh, vs), R), fs)):
  match o:
    case Nv.Ops{+ops, +p, +n2}:
      (+Y, hx, +hy, hp, hn) = h
      +ds = {Con{Nv.Pend.fields{n, t}, rest} : List<&2, Nv.Pend>}
      +c = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), n2, ds, p, ch)
      K.kr.trans(kd, N.St(Nv.Ops.code(ops, c), X, fs), N.St(c, Y, fs), N.St(ch, N.en2(Z, P.pick(sh, vs), R), fs),
        O.ex.run(ops, kd, X, Y, c, fs, hx),
        P.trim.run(me, Z, sh, sm, Nv.Atom.e(), n2, ds, p, ch, kd, Y, vs, R, fs, hn, V.atom.ext(kd, X, Y, Nv.Atom.e(), P.pick(Nv.Mask.or(sh, sm), vs), hy, he), (hp, V.atom.ext(kd, X, Y, Nv.Atom.all(), Z, hy, hz))))

def case.one(+Z: Cd.Val, +rq: Bk.Quan, +j: List<&2, Word(8n)>, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +c1: Cd.Code, +c2: Cd.Code, +E: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  -kd: List<&2, Cd.Def>, hit: Bool, -f: Maybe<&2, Cd.Val>, -t: Cd.Step, hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == hit : Bool}, ef: {Cd.Val.fields(n, b) == f : Maybe<&2, Cd.Val>},
  g: {Cd.Step.case.if(hit, f, c1, c2, case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r), fs) == t : Cd.Step}) ->
  {Cd.State.run(1n, kd, N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r), fs)) == t : Cd.Step}:
  +X = case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r)
  %Equal.sym(Cd.Step, Cd.Step.case(Cd.Val.tup{rq, Cd.Val.lab{j}, b}, k, n, c1, c2, X, fs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), c1, c2, X, fs),
    case.lab(rq, j, b, k, n, c1, c2, X, fs, hd)) : {_ == t : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), hit, e) : {Cd.Step.case.if(_, Cd.Val.fields(n, b), c1, c2, X, fs) == t : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(n, b), f, ef) : {Cd.Step.case.if(hit, _, c1, c2, X, fs) == t : Cd.Step}
  g

def case.step(+Z: Cd.Val, +rq: Bk.Quan, +j: List<&2, Word(8n)>, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +c1: Cd.Code, +c2: Cd.Code, +E: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  -kd: List<&2, Cd.Def>, +hit: Bool, -f: Maybe<&2, Cd.Val>, -t: Cd.Step, hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == hit : Bool}, ef: {Cd.Val.fields(n, b) == f : Maybe<&2, Cd.Val>},
  g: {Cd.Step.case.if(hit, f, c1, c2, case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r), fs) == t : Cd.Step}) ->
  {K.path(1n, kd, N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r), fs)) == K.At{t, 0n} : K.At}:
  K.one(kd, Cd.State{Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, case.env(Z, E, Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r), fs}, t, case.one(Z, rq, j, b, k, n, c1, c2, E, r, fs, kd, hit, f, t, hd, e, ef, g), {==})

def mat.case.hit(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +L: List<&2, Cd.Val>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == True{} : Bool}, ef: {Cd.Val.fields(llen(L), b) == Some{fds(L, Cd.Val.nil{})} : Maybe<&2, Cd.Val>}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.case{llen(L)}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}, fs,
    N.St(Nv.Out.code(h), N.en2(Z, P.pick(N.ms(h), vs), fds(L, r)), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +n = llen(L)
      +ds = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +pr = {Cd.Val.tup{rq, Cd.Val.lab{j}, b} : Cd.Val}
      +X = case.env(Z, E, pr, r)
      +Y = V.snocs(L, X)
      +c1 = case.c1(me, n, t, rest, sh, ch, sm)
      +c2 = case.c2(me, t, rest, sh, sm, cm)
      +t2 = N.St(ch, N.en2(Z, P.pick(sh, vs), fds(L, r)), fs)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.case{n}, k, ds, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{pr, r}), fs), N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), t2,
        (0n, {==}),
        K.kr.trans(kd, N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), N.St(c1, Y, fs), t2,
          (1n, case.step(Z, rq, j, b, k, n, c1, c2, E, r, fs, kd, True{}, Some{fds(L, Cd.Val.nil{})}, N.St(c1, Y, fs), hd, e, ef,
            Equal.cong(Cd.Val, Cd.Step, z => N.St(c1, z, fs), Cd.Val.append(X, fds(L, Cd.Val.nil{})), Y, app_snocs(L, X, {==})))),
          case.tr(me, Z, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), t, rest, n, sh, ch, sm, kd, Y, fds(L, r), vs, fs,
            O.tr.val(kd, Y, Y, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), O.rb(ra(L, Nil{}), r), fds(L, r), rb_ra(L, Nil{}, r),
              O.tr.rebuild(Nv.Atoms.from(n, 5n, Nil{}), kd, Y, Y, ra(L, Nil{}), Cd.Atom.loc{4n}, r, Nat.add(5n, n), Nil{}, {==},
                len.snocs(L, X, 5n, {==}), V.atom.snocs(L, kd, X, Cd.Atom.loc{4n}, r, {==}), ats.from(L, kd, X, 5n, Nil{}, Nil{}, {==}, {==}))),
            V.atom.snocs(L, kd, X, Nv.Atom.e(), E, {==}), V.atom.snocs(L, kd, X, Nv.Atom.all(), Z, {==}))))

def mat.case.miss(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +n: Nat, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.case{n}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}, fs,
    N.St(Nv.Out.code(m), N.en2(Z, P.pick(N.ms(m), vs), Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +pr = {Cd.Val.tup{rq, Cd.Val.lab{j}, b} : Cd.Val}
      +X = case.env(Z, E, pr, r)
      +c1 = case.c1(me, n, t, rest, sh, ch, sm)
      +c2 = case.c2(me, t, rest, sh, sm, cm)
      +t2 = N.St(cm, N.en2(Z, P.pick(sm, vs), Cd.Val.con{pr, r}), fs)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.case{n}, k, ds, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{pr, r}), fs), N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), t2,
        (0n, {==}),
        K.kr.trans(kd, N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), N.St(c2, X, fs), t2,
          (1n, case.step(Z, rq, j, b, k, n, c1, c2, E, r, fs, kd, False{}, Cd.Val.fields(n, b), N.St(c2, X, fs), hd, e, {==}, {==})),
          P.trim.run(me, Z, sm, sh, Nv.Atom.e(), 5n, ds, Nv.Atom.p(), cm, kd, X, vs, Cd.Val.con{pr, r}, fs, {==}, P.or_some(sh, sm, vs), ({==}, {==}))))

# the rest of the pair is no list of n fields
def mat.case.none(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +n: Nat, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == True{} : Bool}, ef: {Cd.Val.fields(n, b) == None{} : Maybe<&2, Cd.Val>}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.case{n}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}, fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +pr = {Cd.Val.tup{rq, Cd.Val.lab{j}, b} : Cd.Val}
      +X = case.env(Z, E, pr, r)
      +c1 = case.c1(me, n, t, rest, sh, ch, sm)
      +c2 = case.c2(me, t, rest, sh, sm, cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.case{n}, k, ds, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{pr, r}), fs), N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), Cd.Step.stuck{},
        (0n, {==}),
        (1n, case.step(Z, rq, j, b, k, n, c1, c2, E, r, fs, kd, True{}, None{}, Cd.Step.stuck{}, hd, e, ef, {==})))

def case.bad(rq: Bk.Quan, l: Bool, +a: Cd.Val, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +c1: Cd.Code, +c2: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>,
  el: {M.is_lab(a) == l : Bool}, g: {Bool.or(Cd.Quan.is_dead(rq), Bool.not(l)) == True{} : Bool}) ->
  {Cd.Step.case(Cd.Val.tup{rq, a, b}, k, n, c1, c2, X, fs) == Cd.Step.stuck{} : Cd.Step}:
  match rq l:
    case Bk.Quan.Q0{} _:
      M.case.dead(a, b, k, n, c1, c2, X, fs)
    case Bk.Quan.Q1{} False{}:
      M.case.nl(Bk.Quan.Q1{}, a, b, k, n, c1, c2, X, fs, el)
    case Bk.Quan.Q2{} False{}:
      M.case.nl(Bk.Quan.Q2{}, a, b, k, n, c1, c2, X, fs, el)
    case Bk.Quan.Q1{} True{}:
      K.ff({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, a, b}, k, n, c1, c2, X, fs) == Cd.Step.stuck{} : Cd.Step}, g)
    case Bk.Quan.Q2{} True{}:
      K.ff({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q2{}, a, b}, k, n, c1, c2, X, fs) == Cd.Step.stuck{} : Cd.Step}, g)

# the first component is dead, or no label
def mat.case.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +n: Nat, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  g: {Bool.or(Cd.Quan.is_dead(rq), Bool.not(M.is_lab(a))) == True{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.case{n}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +pr = {Cd.Val.tup{rq, a, b} : Cd.Val}
      +X = case.env(Z, E, pr, r)
      +c1 = case.c1(me, n, t, rest, sh, ch, sm)
      +c2 = case.c2(me, t, rest, sh, sm, cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.case{n}, k, ds, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{pr, r}), fs), N.St(Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs), Cd.Step.stuck{},
        (0n, {==}),
        (1n, K.one(kd, Cd.State{Cd.Code.case{Cd.Atom.loc{3n}, k, n, c1, c2}, X, fs}, Cd.Step.stuck{}, case.bad(rq, M.is_lab(a), a, b, k, n, c1, c2, X, fs, {==}, g), {==})))

# the label () that ends the fields is no entry of the list
def mat.unit(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.fields{0n, t}, rest}, Nv.Mode.unit{}, k, h, m), vs, r, fs,
    N.St(Nv.Out.code(h), P.env2(rest, me, Z, P.pick(N.ms(h), vs), r), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +E = P.pick(sh, vs)
      (0n, P.enter.run(rest, me, Z, kd, N.en2(Z, E, r), Nv.Atom.e(), Nv.Atom.p(), ch, E, r, fs, {==}, N.pv.mk(rest, me, Z, kd, N.en2(Z, E, r), Nv.Atom.p(), r, ({==}, {==}))))
