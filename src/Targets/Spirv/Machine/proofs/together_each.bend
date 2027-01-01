import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_same.bend as Sa
import ./together_seq.bend as Sq
import ./zones.bend as Zo
import ./deals.bend as D

# Lanes that stay in their deal alone do so one after the other
# =============================================================
#
# The other way of ./together_seq.bend: when each lane ends and stays in what the deal gives it, alone with the buffers of the start, then it does the same behind the lanes before it, as none of these touches its words.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def agree.sym(ts: T.Touches(), +a: Mm.Buffers, +b: Mm.Buffers, h: Sa.Agree(ts, a, b)) -> Sa.Agree(ts, b, a):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +d, +i}, rest} Tuple{x, xs}:
      (Equal.sym(Maybe<&2, U32>, Me.Read(a, d, i), Me.Read(b, d, i), x), agree.sym(rest, a, b, xs))

# each lane from l on, w of them, alone with m
def Alone(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      K.P2(K.P2(Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, Gr.U(l), m))), Zo.Inside(T.Touched(s, vs, k, Gr.U(l), m), D.Zones(l, ds))), Alone(p, 1n+l, s, vs, k, ds, m))

def found(m: Maybe<&2, Me.St>, h: Yes(Maybe.is_some(&2, Me.St, m))) -> Sigma<&2, &2, Me.St, x => {m == Some{x} : Maybe<&2, Me.St>}>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, Me.St, x => {None{} == Some{x} : Maybe<&2, Me.St>}>, h)
    case Some{+x}:
      (x, {==})

# one lane behind the others: u is what they left
def One(+l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Me.St, x => K.P2({T.Run(s, vs, k, Gr.U(l), u) == Some{x} : Maybe<&2, Me.St>}, Zo.Inside(T.Touched(s, vs, k, Gr.U(l), u), D.Zones(l, ds)))>

def one.of(+l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +x: Me.St, +i: Zo.Inside(T.Touched(s, vs, k, Gr.U(l), m), D.Zones(l, ds)),
  h: K.P2({T.Touched(s, vs, k, Gr.U(l), u) == T.Touched(s, vs, k, Gr.U(l), m) : T.Touches()}, Sa.Res(T.Touched(s, vs, k, Gr.U(l), m), T.Run(s, vs, k, Gr.U(l), u), x))) -> One(l, s, vs, k, ds, u):
  match h:
    case Tuple{+e, Tuple{+u2, Tuple{+r, _}}}:
      (Me.St{C.St.vs(x), u2}, (r, (%Equal.sym(T.Touches(), T.Touched(s, vs, k, Gr.U(l), u), T.Touched(s, vs, k, Gr.U(l), m), e) : Zo.Inside(_, D.Zones(l, ds)); i)))

def one(+l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), +p: Sq.Past(l, s, vs, k, ds, m, u), +i: Zo.Inside(T.Touched(s, vs, k, Gr.U(l), m), D.Zones(l, ds)), y: Sigma<&2, &2, Me.St, x => {T.Run(s, vs, k, Gr.U(l), m) == Some{x} : Maybe<&2, Me.St>}>) -> One(l, s, vs, k, ds, u):
  match y:
    case Tuple{+x, +r}:
      +ts = T.Touched(s, vs, k, Gr.U(l), m)
      one.of(l, s, vs, k, ds, m, u, x, i, Sq.alike(s, vs, k, Gr.U(l), m, u, x, r, agree.sym(ts, u, m, Sq.back(l, l, s, vs, k, ds, m, u, ts, fine, K.le.refl(l), p, i))))

def go(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +x: Me.St, +r: {T.Run(s, vs, k, Gr.U(l), u) == Some{x} : Maybe<&2, Me.St>}, +i: Zo.Inside(T.Touched(s, vs, k, Gr.U(l), u), D.Zones(l, ds)), rest: Sq.Seq(w, 1n+l, s, vs, k, ds, T.St.buffers(x))) -> Sq.Seq(1n+w, l, s, vs, k, ds, u):
  (x, (r, (i, rest)))

def more(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +p: Sq.Past(l, s, vs, k, ds, m, u), y: One(l, s, vs, k, ds, u),
  next: @+v: Mm.Buffers -> @+q: Sq.Past(1n+l, s, vs, k, ds, m, v) -> Sq.Seq(w, 1n+l, s, vs, k, ds, v)) -> Sq.Seq(1n+w, l, s, vs, k, ds, u):
  match y:
    case Tuple{+x, Tuple{+r, +i}}:
      go(w, l, s, vs, k, ds, m, u, x, r, i, next(T.St.buffers(x))((u, (p, (x, (r, (i, {==})))))))

def seq(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), +p: Sq.Past(l, s, vs, k, ds, m, u), h: Alone(w, l, s, vs, k, ds, m)) -> Sq.Seq(w, l, s, vs, k, ds, u):
  match w h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{Tuple{+a, +i}, +rest}:
      more(q, l, s, vs, k, ds, m, u, p, one(l, s, vs, k, ds, m, u, fine, p, i, found(T.Run(s, vs, k, Gr.U(l), m), a)), +v => +q2 => seq(q, 1n+l, s, vs, k, ds, m, v, fine, q2, rest))

# LAW: all lanes, from the buffers of the start on
def all(+w: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), h: Alone(w, 0n, s, vs, k, ds, m)) -> Sq.Seq(w, 0n, s, vs, k, ds, m):
  seq(w, 0n, s, vs, k, ds, m, m, fine, {==}, h)
