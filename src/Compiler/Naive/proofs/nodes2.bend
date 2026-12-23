# Naive: what the code of a Prj, a Mat and an Efq does
# ====================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N

# Prj
# ---

def prj.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, -kd: List<&2, Cd.Def>, -x: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.arg{t}, rest}, o), vs, N.ar(False{}, x, r), fs, N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), vs), Cd.Val.con{x, r}), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (2n, {==})

def prj.arg.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, -kd: List<&2, Cd.Def>, -x: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.arg{t}, rest}, o), vs, N.ar(True{}, x, r), fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (2n, {==})

def prj.two(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, -kd: List<&2, Cd.Def>, -a: Cd.Val, -b: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.two{t}, rest}, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs,
    N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), vs), Cd.Val.con{a, N.ar(False{}, b, r)}), fs)):
  match rq o:
    case Bk.Quan.Q0{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(N.KN(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}, fs,
        N.St(c, N.en2(Z, P.pick(s, vs), Cd.Val.con{a, N.ar(False{}, b, r)}), fs)), hd)
    case Bk.Quan.Q1{} Nv.Out{+s, +c, _, _, _}:
      (5n, {==})
    case Bk.Quan.Q2{} Nv.Out{+s, +c, _, _, _}:
      (5n, {==})

def prj.two.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, -kd: List<&2, Cd.Def>, -a: Cd.Val, -b: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.two{t}, rest}, o), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}, fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (1n, {==})

# Prj on the fields of a constructor has the code of its child
def prj.fields(+me: Maybe<&2, List<&2, Word(8n)>>, +n: Nat, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out) ->
  K.P2({Nv.Out.code(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+n, t}, rest}, o)) == Nv.Out.code(o) : Cd.Code},
    {N.ms(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+n, t}, rest}, o)) == N.ms(o) : List<&2, Bool>}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      ({==}, {==})

# Labels
# ------

def is_lab(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.lab{_}:
      True{}
    case _:
      False{}

def is_tup(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, _, _}:
      True{}
    case _:
      False{}

def mat.nl(v: Cd.Val, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>, e: {is_lab(v) == False{} : Bool}) ->
  {Cd.Step.mat(v, k, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.lab{j}:
      K.ft({Cd.Step.mat(Cd.Val.lab{j}, k, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}, e)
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
    case Cd.Val.con{_, _}:
      {==}

def case.dead(v: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, v, t}, k, n, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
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
    case Cd.Val.con{_, _}:
      {==}

def case.nl(q: Bk.Quan, v: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>, e: {is_lab(v) == False{} : Bool}) ->
  {Cd.Step.case(Cd.Val.tup{q, v, t}, k, n, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}:
  match q v:
    case Bk.Quan.Q0{} v0:
      case.dead(v0, t, k, n, h, m, X, fs)
    case Bk.Quan.Q1{} Cd.Val.lab{j}:
      K.ft({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, t}, k, n, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}, e)
    case Bk.Quan.Q1{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.lab{j}:
      K.ft({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, t}, k, n, h, m, X, fs) == Cd.Step.stuck{} : Cd.Step}, e)
    case Bk.Quan.Q2{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.con{_, _}:
      {==}

# Mat on one argument
# -------------------

def mat.env(Z: Cd.Val, E: Cd.Val, +x: Cd.Val, +r: Cd.Val) -> Cd.Val:
  Cd.Val.con{E, Cd.Val.con{N.ar(False{}, x, r), Cd.Val.con{Z, Cd.Val.con{N.fl(False{}), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}}}

def pick.of(hit: Bool, -h: Cd.Code, -m: Cd.Code, -X: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.pick(hit, h, m, X, fs) == N.St(Bool.pick(Cd.Code, hit, h, m), X, fs) : Cd.Step}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.one(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>, hit: Bool,
  ha: {Cd.Atom.val(kd, X, a) == Some{Cd.Val.lab{j}} : Maybe<&2, Cd.Val>}, e: {Sd.Name.is_eq(j, k) == hit : Bool}) ->
  {Cd.State.run(1n, kd, N.St(Cd.Code.mat{a, k, h, m}, X, fs)) == N.St(Bool.pick(Cd.Code, hit, h, m), X, fs) : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{Cd.Val.lab{j}}, ha) :
    {Cd.Step.with(_, v => Cd.Step.mat(v, k, h, m, X, fs)) == N.St(Bool.pick(Cd.Code, hit, h, m), X, fs) : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), hit, e) : {Cd.Step.pick(_, h, m, X, fs) == N.St(Bool.pick(Cd.Code, hit, h, m), X, fs) : Cd.Step}
  pick.of(hit, h, m, X, fs)

def pick.step(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>, +hit: Bool,
  ha: {Cd.Atom.val(kd, X, a) == Some{Cd.Val.lab{j}} : Maybe<&2, Cd.Val>}, e: {Sd.Name.is_eq(j, k) == hit : Bool}) ->
  {K.path(1n, kd, N.St(Cd.Code.mat{a, k, h, m}, X, fs)) == K.At{N.St(Bool.pick(Cd.Code, hit, h, m), X, fs), 0n} : K.At}:
  K.one(kd, Cd.State{Cd.Code.mat{a, k, h, m}, X, fs}, N.St(Bool.pick(Cd.Code, hit, h, m), X, fs), pick.one(kd, a, j, k, h, m, X, fs, hit, ha, e), {==})

def nl.one(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +v: Cd.Val, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>,
  ha: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, e: {is_lab(v) == False{} : Bool}) ->
  {Cd.State.run(1n, kd, N.St(Cd.Code.mat{a, k, h, m}, X, fs)) == Cd.Step.stuck{} : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{v}, ha) :
    {Cd.Step.with(_, y => Cd.Step.mat(y, k, h, m, X, fs)) == Cd.Step.stuck{} : Cd.Step}
  mat.nl(v, k, h, m, X, fs, e)

def nl.step(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +v: Cd.Val, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +X: Cd.Val, +fs: List<&2, Cd.Frame>,
  ha: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, e: {is_lab(v) == False{} : Bool}) ->
  {K.path(1n, kd, N.St(Cd.Code.mat{a, k, h, m}, X, fs)) == K.At{Cd.Step.stuck{}, 0n} : K.At}:
  K.one(kd, Cd.State{Cd.Code.mat{a, k, h, m}, X, fs}, Cd.Step.stuck{}, nl.one(kd, a, v, k, h, m, X, fs, ha, e), {==})

def mat.one.hit(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  e: {Sd.Name.is_eq(j, k) == True{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{}, k, h, m), vs, N.ar(False{}, Cd.Val.lab{j}, r), fs,
    N.St(Nv.Out.code(h), P.env2(rest, me, Z, P.pick(N.ms(h), vs), r), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +X = mat.env(Z, E, Cd.Val.lab{j}, r)
      +c1 = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, ds, Nv.Atom.p(), cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.one{}, k, ds, sh, ch, sm, cm), N.en2(Z, E, N.ar(False{}, Cd.Val.lab{j}, r)), fs), N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs),
        N.St(ch, P.env2(rest, me, Z, P.pick(sh, vs), r), fs),
        (2n, {==}),
        K.kr.trans(kd, N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), N.St(c1, X, fs), N.St(ch, P.env2(rest, me, Z, P.pick(sh, vs), r), fs),
          (1n, pick.step(kd, Cd.Atom.loc{5n}, j, k, c1, c2, X, fs, True{}, {==}, e)),
          P.trim.run(me, Z, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch, kd, X, vs, r, fs, {==}, {==}, N.pv.mk(rest, me, Z, kd, X, Cd.Atom.loc{6n}, r, ({==}, {==})))))

def mat.one.miss(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  e: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{}, k, h, m), vs, N.ar(False{}, Cd.Val.lab{j}, r), fs,
    N.St(Nv.Out.code(m), N.en2(Z, P.pick(N.ms(m), vs), N.ar(False{}, Cd.Val.lab{j}, r)), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +X = mat.env(Z, E, Cd.Val.lab{j}, r)
      +c1 = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, ds, Nv.Atom.p(), cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.one{}, k, ds, sh, ch, sm, cm), N.en2(Z, E, N.ar(False{}, Cd.Val.lab{j}, r)), fs), N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs),
        N.St(cm, N.en2(Z, P.pick(sm, vs), N.ar(False{}, Cd.Val.lab{j}, r)), fs),
        (2n, {==}),
        K.kr.trans(kd, N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), N.St(c2, X, fs), N.St(cm, N.en2(Z, P.pick(sm, vs), N.ar(False{}, Cd.Val.lab{j}, r)), fs),
          (1n, pick.step(kd, Cd.Atom.loc{5n}, j, k, c1, c2, X, fs, False{}, {==}, e)),
          P.trim.run(me, Z, sm, sh, Nv.Atom.e(), 7n, ds, Nv.Atom.p(), cm, kd, X, vs, N.ar(False{}, Cd.Val.lab{j}, r), fs, {==}, P.or_some(sh, sm, vs), ({==}, {==}))))

def mat.one.nl(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  e: {is_lab(x) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{}, k, h, m), vs, N.ar(False{}, x, r), fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +ds = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +X = mat.env(Z, E, x, r)
      +c1 = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, ds, Nv.Atom.p(), cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.one{}, k, ds, sh, ch, sm, cm), N.en2(Z, E, N.ar(False{}, x, r)), fs), N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), Cd.Step.stuck{},
        (2n, {==}),
        (1n, nl.step(kd, Cd.Atom.loc{5n}, x, k, c1, c2, X, fs, {==}, e)))

def mat.one.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, -kd: List<&2, Cd.Def>, -x: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{}, k, h, m), vs, N.ar(True{}, x, r), fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (2n, {==})

# Mat on the first component of a pair
# ------------------------------------

def mat.two.env(Z: Cd.Val, E: Cd.Val, +rq: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val) -> Cd.Val:
  Cd.Val.con{E, Cd.Val.con{Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, Cd.Val.con{Z, Cd.Val.con{Cd.Val.tup{rq, a, b}, Cd.Val.con{r, Cd.Val.con{a, Cd.Val.con{b,
    Cd.Val.con{Cd.Val.con{b, r}, Cd.Val.con{N.ar(False{}, b, r), Cd.Val.nil{}}}}}}}}}}

def mat.two.c1(me: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, ch: Cd.Code, +sm: List<&2, Bool>, cm: Cd.Code) -> Cd.Code:
  Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, ch)

def mat.two.c2(me: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, ch: Cd.Code, +sm: List<&2, Bool>, cm: Cd.Code) -> Cd.Code:
  Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{9n},
    Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Cd.Atom.loc{10n}, cm)}}

# up to the match on the label
def mat.two.go(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code,
  -kd: List<&2, Cd.Def>, -a: Cd.Val, -b: Cd.Val, -r: Cd.Val, -E: Cd.Val, -fs: List<&2, Cd.Frame>, hd: {Cd.Quan.is_dead(rq) == False{} : Bool}) ->
  K.KR1(kd, N.St(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
    N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, mat.two.c1(me, k, t, rest, sh, ch, sm, cm), mat.two.c2(me, k, t, rest, sh, ch, sm, cm)}, mat.two.env(Z, E, rq, a, b, r), fs)):
  match rq:
    case Bk.Quan.Q0{}:
      K.ft(K.KR1(kd, N.St(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}), fs),
        N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, mat.two.c1(me, k, t, rest, sh, ch, sm, cm), mat.two.c2(me, k, t, rest, sh, ch, sm, cm)}, mat.two.env(Z, E, Bk.Quan.Q0{}, a, b, r), fs)), hd)
    case Bk.Quan.Q1{}:
      (3n, {==})
    case Bk.Quan.Q2{}:
      (3n, {==})

def mat.two.hit(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == True{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.two{}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}, fs,
    N.St(Nv.Out.code(h), N.en2(Z, P.pick(N.ms(h), vs), N.ar(False{}, b, r)), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +a = {Cd.Val.lab{j} : Cd.Val}
      +X = mat.two.env(Z, E, rq, a, b, r)
      +c1 = mat.two.c1(me, k, t, rest, sh, ch, sm, cm)
      +c2 = mat.two.c2(me, k, t, rest, sh, ch, sm, cm)
      +t2 = N.St(ch, N.en2(Z, P.pick(sh, vs), N.ar(False{}, b, r)), fs)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), t2,
        mat.two.go(me, Z, rq, t, rest, k, sh, ch, sm, cm, kd, a, b, r, E, fs, hd),
        K.kr.trans(kd, N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), N.St(c1, X, fs), t2,
          (1n, pick.step(kd, Cd.Atom.loc{5n}, j, k, c1, c2, X, fs, True{}, {==}, e)),
          P.trim.run(me, Z, sh, sm, Nv.Atom.e(), 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, ch, kd, X, vs, N.ar(False{}, b, r), fs, {==}, {==}, ({==}, {==}))))

def mat.two.miss(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +j: List<&2, Word(8n)>, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.two{}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, Cd.Val.lab{j}, b}, r}, fs,
    N.St(Nv.Out.code(m), N.en2(Z, P.pick(N.ms(m), vs), N.ar(False{}, Cd.Val.lab{j}, N.ar(False{}, b, r))), fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +a = {Cd.Val.lab{j} : Cd.Val}
      +X = mat.two.env(Z, E, rq, a, b, r)
      +R = N.ar(False{}, a, N.ar(False{}, b, r))
      +X2 = Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{a, N.ar(False{}, b, r)}), R)
      +c1 = mat.two.c1(me, k, t, rest, sh, ch, sm, cm)
      +c2 = mat.two.c2(me, k, t, rest, sh, ch, sm, cm)
      +c3 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Cd.Atom.loc{10n}, cm)
      +t2 = N.St(cm, N.en2(Z, P.pick(sm, vs), R), fs)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), t2,
        mat.two.go(me, Z, rq, t, rest, k, sh, ch, sm, cm, kd, a, b, r, E, fs, hd),
        K.kr.trans(kd, N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), N.St(c2, X, fs), t2,
          (1n, pick.step(kd, Cd.Atom.loc{5n}, j, k, c1, c2, X, fs, False{}, {==}, e)),
          K.kr.trans(kd, N.St(c2, X, fs), N.St(c3, X2, fs), t2,
            (2n, {==}),
            P.trim.run(me, Z, sm, sh, Nv.Atom.e(), 11n, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Cd.Atom.loc{10n}, cm, kd, X2, vs, R, fs, {==}, P.or_some(sh, sm, vs), ({==}, {==})))))

def mat.two.nl(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(rq) == False{} : Bool}, e: {is_lab(a) == False{} : Bool}) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.two{}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      +E = P.pick(Nv.Mask.or(sh, sm), vs)
      +X = mat.two.env(Z, E, rq, a, b, r)
      +c1 = mat.two.c1(me, k, t, rest, sh, ch, sm, cm)
      +c2 = mat.two.c2(me, k, t, rest, sh, ch, sm, cm)
      K.kr.trans1(kd, N.St(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), N.en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        N.St(Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}, X, fs), Cd.Step.stuck{},
        mat.two.go(me, Z, rq, t, rest, k, sh, ch, sm, cm, kd, a, b, r, E, fs, hd),
        (1n, nl.step(kd, Cd.Atom.loc{5n}, a, k, c1, c2, X, fs, {==}, e)))

def mat.two.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, -kd: List<&2, Cd.Def>, -a: Cd.Val, -b: Cd.Val, -r: Cd.Val, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  N.KN(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.two{}, k, h, m), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}, fs, Cd.Step.stuck{}):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (1n, {==})
