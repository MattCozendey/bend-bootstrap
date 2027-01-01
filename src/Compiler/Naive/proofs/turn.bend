# Naive: a turn, from related starts to related ends
# ==================================================
#
# A turn of a session starts with the call of a value on the input, and it ends
# with a value. When the K machine and Eval start it from related states, they end
# it with related values, and the next turn can call a part of them. The laws of
# ../spec.bend are the case of the first turn (final.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ./state.bend as S
import ./state3.bend as S3
import ./size.bend as Si
import ../../../Shared/proofs/lin.bend as Li
import ./words.bend as Wd
import ./peak.bend as Pk
import ./simsa.bend as Sz
import ./fwd.bend as Fw
import ./bwd.bend as Bw
import ./bytes.bend as By

# the K value v is Eval's value t
def Of(+ds: List<&2, Bk.Def>, -v: Cd.Val, -t: Bk.Term) -> Data:
  Sigma<&2, &2, Gh.G, g => K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), K.P2({Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}, {Gh.tm(g) == t : Bk.Term})))>

# K's step s and Eval's term t are at the same place of the same run; kf: the
# frames of K below it
def Same(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step, -t: Bk.Term) -> Data:
  Sigma<&2, &2, S.Cf, c => K.P2(S.Ok(c, ds), K.P2({S.als(c) == True{} : Bool}, K.P2({S.kst(ds, c, kf) == s : Cd.Step}, {S.tms(c) == t : Bk.Term})))>

# K gets from the step s to the value v, for the frames kf. The words that it holds
# at the ends of the blocks on the way: 5/2 for each of G nodes, and kf, at most
def To(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, -v: Cd.Val, +G: Nat) -> Data:
  Pk.KZ(Nv.Book.code(ds), s, Cd.Step.ret(v, kf), Bw.BG(G, kf))

# K's run ends with the value v
def Ends(+ds: List<&2, Bk.Def>, -s: Cd.Step, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Nat, n => {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.done{v} : Cd.Step}>

# Eval's run gets to the term u
def Gets(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, m => {El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}>

# Ends
# ----

def dval(t: Cd.Step, d: Cd.Val) -> Cd.Val:
  match t:
    case Cd.Step.done{v}:
      v
    case _:
      d

def done.inj(+v: Cd.Val, +w: Cd.Val, e: {Cd.Step.done{v} == Cd.Step.done{w} : Cd.Step}) -> {v == w : Cd.Val}:
  Equal.cong(Cd.Step, Cd.Val, t => dval(t, v), Cd.Step.done{v}, Cd.Step.done{w}, e)

def is_done(t: Cd.Step) -> Bool:
  match t:
    case Cd.Step.done{_}:
      True{}
    case _:
      False{}

# the end of the machine is the value g
def end.val(+ds: List<&2, Bk.Def>, +g: Gh.G, +n: Nat, -e: Cd.Step, r: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Nil{})) == e : Cd.Step}) -> {Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)} == e : Cd.Step}:
  +d = {Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)} : Cd.Step}
  Equal.trans(Cd.Step, d, Cd.State.run(n, Nv.Book.code(ds), d), e, Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), d), d, K.run_done(n, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), g))), r)

# K ends with e: Eval gets to a value, and K from this value to e
def so(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, kf, s, t), +n: Nat, +e: Cd.Step, +he: {S3.nx(e) == False{} : Bool}, +r: {Cd.State.run(n, Nv.Book.code(ds), s) == e : Cd.Step}) -> Fw.So(True{}, ds, kf, t, e):
  (+c, +ok, +a, +ks, +kt) = h
  %kt : Fw.So(True{}, ds, kf, _, e)
  %a : Fw.So(_, ds, kf, S.tms(c), e)
  Fw.sound(n, ds, kf, e, he, c, ok, (%Equal.sym(Cd.Step, S.kst(ds, c, kf), s, ks) : {Cd.State.run(n, Nv.Book.code(ds), _) == e : Cd.Step}; r : {Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, c, kf)) == e : Cd.Step}))

def sound.of(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Cd.Val, h: Fw.So(True{}, ds, Nil{}, t, Cd.Step.done{v})) -> Sigma<&2, &2, Bk.Term, u => K.P2(Gets(ds, t, u), Of(ds, v, u))>:
  (+g, +hf, +hw, +hm, (+k, ek)) = h
  (Gh.tm(g), hm, (g, hf, hw, done.inj(Gh.val(Nv.Sigs.of(ds), g), v, end.val(ds, g, k, Cd.Step.done{v}, ek)), {==}))

# what the machine gives, Eval gives
def sound(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, Nil{}, s, t), +n: Nat, +v: Cd.Val, r: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.done{v} : Cd.Step}) -> Sigma<&2, &2, Bk.Term, u => K.P2(Gets(ds, t, u), Of(ds, v, u))>:
  sound.of(ds, t, v, so(ds, Nil{}, s, t, h, n, Cd.Step.done{v}, {==}, r))

def wrong.of(+ds: List<&2, Bk.Def>, -t: Bk.Term, h: Fw.So(True{}, ds, Nil{}, t, Cd.Step.wrong{})) -> Empty:
  (+g, _, _, _, (+k, ek)) = h
  K.ft(Empty, Equal.cong(Cd.Step, Bool, z => is_done(z), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}, Cd.Step.wrong{}, end.val(ds, g, k, Cd.Step.wrong{}, ek)))

# the machine has a rule for each of its states
def never_wrong(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, Nil{}, s, t), +n: Nat, r: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  wrong.of(ds, t, so(ds, Nil{}, s, t, h, n, Cd.Step.wrong{}, {==}, r))

def mid.of(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, -u: Bk.Term, +G: Nat, h: Bw.Co(ds, kf, s, u, G)) -> Sigma<&2, &2, Cd.Val, v => K.P2(To(ds, kf, s, v, G), Of(ds, v, u))>:
  (+g, +hf, +hw, +et, k) = h
  (Gh.val(Nv.Sigs.of(ds), g), k, (g, hf, hw, {==}, et))

# what Eval gives, the machine gives to the frames kf
def mid(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, kf, s, t), +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), r: {El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) ->
  Sigma<&2, &2, Cd.Val, v => K.P2(To(ds, kf, s, v, Pg.Program.largest.go(m, ds, t)), Of(ds, v, u))>:
  (+c, +ok, +a, +ks, +kt) = h
  +G = Pg.Program.largest.go(m, ds, t)
  mid.of(ds, kf, s, u, G, (%ks : Bw.Co(ds, kf, _, u, G);
    Bw.complete(m, S.mw(c), ds, kf, c, ok, a, u, G, hv, (m, 0n, {==}, (%Equal.sym(Bk.Term, S.tms(c), t, kt) : {El.Eval.run(m, ds, Some{_}) == Some{u} : Maybe<Bk.Term>}; r : {El.Eval.run(m, ds, Some{S.tms(c)}) == Some{u} : Maybe<Bk.Term>}),
      (%Equal.sym(Bk.Term, S.tms(c), t, kt) : Li.Le(Bw.Lg(m, ds, _), G); Si.le.refl(G) : Li.Le(Bw.Lg(m, ds, S.tms(c)), G))), (0n, {==}))
    : Bw.Co(ds, kf, s, u, G)))

def complete.of(+ds: List<&2, Bk.Def>, +s: Cd.Step, -u: Bk.Term, +G: Nat, h: Sigma<&2, &2, Cd.Val, v => K.P2(To(ds, Nil{}, s, v, G), Of(ds, v, u))>) -> Sigma<&2, &2, Cd.Val, v => K.P2(Ends(ds, s, v), Of(ds, v, u))>:
  (+v, (+w, (+j, ej), _), hv) = h
  (v, (j, K.run.of(j, Nv.Book.code(ds), s, Cd.Step.done{v}, w, ej)), hv)

def complete(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, Nil{}, s, t), +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), r: {El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) -> Sigma<&2, &2, Cd.Val, v => K.P2(Ends(ds, s, v), Of(ds, v, u))>:
  complete.of(ds, s, u, Pg.Program.largest.go(m, ds, t), mid(ds, Nil{}, s, t, h, m, u, hv, r))

def memory.of(+ds: List<&2, Bk.Def>, +s: Cd.Step, -u: Bk.Term, +G: Nat, h: Sigma<&2, &2, Cd.Val, v => K.P2(To(ds, Nil{}, s, v, G), Of(ds, v, u))>, +n: Nat, +x: Cd.State, +w: Nat, er: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.next{x} : Cd.Step}, ew: {Sp.State.words(Nv.Book.code(ds), x) == Some{w} : Maybe<&2, Nat>}) -> Li.Le(Nat.mul(2n, w), Nat.mul(5n, G)):
  (+v, k, _) = h
  %K.add_zero(Nat.mul(5n, G)) : Li.Le(Nat.mul(2n, w), _)
  Pk.way(Nv.Book.code(ds), s, v, Bw.BG(G, Nil{}), k, n, x, w, er, ew)

# the words that K holds at the end of a block, on the way to what Eval gives
def memory(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Same(ds, Nil{}, s, t), +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), r: {El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  +n: Nat, +x: Cd.State, +w: Nat, er: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.next{x} : Cd.Step}, ew: {Sp.State.words(Nv.Book.code(ds), x) == Some{w} : Maybe<&2, Nat>}) -> Li.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, t))):
  memory.of(ds, s, u, Pg.Program.largest.go(m, ds, t), mid(ds, Nil{}, s, t, h, m, u, hv, r), n, x, w, er, ew)

# a value has room in its term
def room(+ds: List<&2, Bk.Def>, -v: Cd.Val, -t: Bk.Term, +h: Of(ds, v, t)) -> Li.Le(Nat.add(Nat.mul(2n, Sp.Val.words(v, False{})), 5n), Nat.mul(5n, Pg.Term.size(t))):
  (+g, _, +hw, +ev, +et) = h
  %ev : Li.Le(Nat.add(Nat.mul(2n, Sp.Val.words(_, False{})), 5n), Nat.mul(5n, Pg.Term.size(t)))
  %et : Li.Le(Nat.add(Nat.mul(2n, Sp.Val.words(Gh.val(Nv.Sigs.of(ds), g), False{})), 5n), Nat.mul(5n, Pg.Term.size(_)))
  Wd.val(g, ds, Nv.Sigs.of(ds), hw)

# Starts
# ------

# a call of a value
def call(+ds: List<&2, Bk.Def>, -f: Cd.Val, -tf: Bk.Term, -x: Cd.Val, -tx: Bk.Term, +hf: Of(ds, f, tf), +hx: Of(ds, x, tx)) -> Same(ds, Nil{}, Cd.Step.app(Nv.Book.code(ds), False{}, f, x, Nil{}), Bk.Term.App{Bk.Quan.Q1{}, tf, tx}):
  (+g, +gf, +gw, +gv, +gt) = hf
  (+y, +yf, +yw, +yv, +yt) = hx
  (S.Cf.cal{g, Bk.Quan.Q1{}, y, Nil{}}, (gf, gw, yf, yw, {==}), {==},
    (%gv : {Cd.Step.app(Nv.Book.code(ds), False{}, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), y), Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, _, x, Nil{}) : Cd.Step};
      (%yv : {Cd.Step.app(Nv.Book.code(ds), False{}, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), y), Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, Gh.val(Nv.Sigs.of(ds), g), _, Nil{}) : Cd.Step}; {==}
        : {Cd.Step.app(Nv.Book.code(ds), False{}, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), y), Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, Gh.val(Nv.Sigs.of(ds), g), x, Nil{}) : Cd.Step})
      : {S.kst(ds, S.Cf.cal{g, Bk.Quan.Q1{}, y, Nil{}}, Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, f, x, Nil{}) : Cd.Step}),
    (%gt : {Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(y)} == Bk.Term.App{Bk.Quan.Q1{}, _, tx} : Bk.Term};
      (%yt : {Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(y)} == Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), _} : Bk.Term}; {==} : {Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(y)} == Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), tx} : Bk.Term})
      : {S.tms(S.Cf.cal{g, Bk.Quan.Q1{}, y, Nil{}}) == Bk.Term.App{Bk.Quan.Q1{}, tf, tx} : Bk.Term}))

def main() -> List<&2, Word(8n)>:
  Pg.Program.name.main()

def first.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +h: Of(ds, Sp.Val.of(Pg.Program.bytes(i)), Pg.Program.bytes(i))) ->
  Same(ds, Nil{}, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i)):
  (+y, +yf, +yw, +yv, +yt) = h
  +c = {S.Cf.ev{Bk.Term.Ref{main()}, Gh.G.nil{}, [S.Fr.start{y}]} : S.Cf}
  +o = Nv.Ref.out(main(), Nm.Trie.get(Nv.Sig, main(), Nv.Sigs.of(ds)))
  +A = {Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
  (c, ({==}, ((yf, yw), {==})), {==},
    (%yv : {S.kst(ds, c, Nil{}) == N.St(Nv.Out.code(o), P.en1(Cd.Val.nil{}), [Cd.Frame{A, P.en1(_)}]) : Cd.Step};
      (%Equal.sym(List<&2, Bool>, N.ms(o), Nil{}, Sz.ref.ms(Nm.Trie.get(Nv.Sig, main(), Nv.Sigs.of(ds)), main())) :
          {N.St(Nv.Out.code(o), P.en1(P.pick(_, Cd.Val.nil{})), [Cd.Frame{A, P.en1(Gh.val(Nv.Sigs.of(ds), y))}]) == N.St(Nv.Out.code(o), P.en1(Cd.Val.nil{}), [Cd.Frame{A, P.en1(Gh.val(Nv.Sigs.of(ds), y))}]) : Cd.Step}; {==}
        : {S.kst(ds, c, Nil{}) == N.St(Nv.Out.code(o), P.en1(Cd.Val.nil{}), [Cd.Frame{A, P.en1(Gh.val(Nv.Sigs.of(ds), y))}]) : Cd.Step})
      : {S.kst(ds, c, Nil{}) == Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)) : Cd.Step}),
    Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{main()}, z}, Gh.tm(y), Pg.Program.bytes(i), yt))

# Values
# ------

def data.of(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: By.GD<t, Nv.Sigs.of(ds), ds>) -> Of(ds, Sp.Val.of(t), t):
  match h:
    case By.GD.mk{ht, hv, hf, hw}:
      (By.gd(t), hf, hw, hv, ht)

# pairs, labels and Rfl
def data(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: {By.isd(t) == True{} : Bool}) -> Of(ds, Sp.Val.of(t), t):
  data.of(ds, t, By.gd.ok(t, Nv.Sigs.of(ds), ds, h))

# the input
def input(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> Of(ds, Sp.Val.of(Pg.Program.bytes(i)), Pg.Program.bytes(i)):
  data(ds, Pg.Program.bytes(i), By.bytes.d(i))

# the call of main on the input i
def first(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) -> Same(ds, Nil{}, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i)):
  first.of(ds, i, input(ds, i))

# related values hold the same bytes
def out(+ds: List<&2, Bk.Def>, -v: Cd.Val, -t: Bk.Term, +h: Of(ds, v, t)) -> {Sp.Val.bytes(v) == Pg.Program.unbytes(t) : Maybe<&2, List<&2, Word(8n)>>}:
  (+g, _, +hw, +ev, +et) = h
  %ev : {Sp.Val.bytes(_) == Pg.Program.unbytes(t) : Maybe<&2, List<&2, Word(8n)>>}
  %et : {Sp.Val.bytes(Gh.val(Nv.Sigs.of(ds), g)) == Pg.Program.unbytes(_) : Maybe<&2, List<&2, Word(8n)>>}
  By.val.bytes(g, Nv.Sigs.of(ds), ds, hw)

# Eval takes t as a value
def vl(+ds: List<&2, Bk.Def>, -v: Cd.Val, -t: Bk.Term, +h: Of(ds, v, t)) -> E.Vl(ds, t):
  (+g, +hf, +hw, _, +et) = h
  %et : E.Vl(ds, _)
  G2.vl.full(g, ds, hw, hf)
