import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../rest.bend as Y
import ../small.bend as Sb
import ./heads_typed.bend as Hd
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# A small book where no opaque def has its body
# =============================================
#
# Then each opaque def is a head there. So a def that the core accepts in it is good with any bodies for the opaque defs.

def Defs() -> Data:
  List<&2, Bk.Def>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# the same parts of the two books
def kept(ds: Defs(), es: Defs(), +ks: Names(), +h: L.Defs.Resealed(ds, es)) -> L.Defs.Resealed(D.Defs.keep(ds, ks), D.Defs.keep(es, ks)):
  match ds es h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} h:
      Empty.absurd(L.Defs.Resealed(ds, D.Defs.keep(es, ks)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(L.Defs.Resealed(D.Defs.keep(ds, ks), es), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{_, +U, +w, +p}, +more} Tuple{+ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}:
      %ek : L.Defs.Resealed(Te.if.has(ks, k, T, v, o, rest), D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{_, U, w, p}, D.Defs.keep(more, ks)))
      By.bool(Th.Names.has(ks, k), b => L.Defs.Resealed(Te.if.Def(b, k, T, v, o, rest, ks), D.Defs.keep.if(b, Bk.Def{k, U, w, p}, D.Defs.keep(more, ks))), ({==}, (eT, (eo, (ev, kept(rest, more, ks, h))))), kept(rest, more, ks, h))

# The heads
# ---------

def body(b: Bool, o: Bool, -plain: Bool, -k: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -w: Bk.Term, ev: L.Body.Kept(o, v, w), h: K.No(Bool.and(o, Bool.not(b))), -r: Defs(), -r2: Defs(), ih: Hd.Heads(r, r2)) ->
  Hd.Heads(Con{Sl.Def.headed(b, plain, k, T, v, o), r}, Con{Bk.Def{k, T, w, o}, r2}):
  match b o:
    case True{} _:
      ({==}, ({==}, (Hd.BodyOf.head{{==}}, ih)))
    case False{} False{}:
      ({==}, ({==}, (Hd.BodyOf.same{ev}, ih)))
    case False{} True{}:
      K.ft(Hd.Heads(Con{Sl.Def.headed(b, plain, k, T, v, o), r}, Con{Bk.Def{k, T, w, o}, r2}), h)

def heads(ds: Defs(), es: Defs(), +real: Nm.Trie<Bool>, +plain: Bool, h: L.Defs.Resealed(ds, es), +e: K.No(Sb.Defs.is_open(ds, real))) -> Hd.Heads(Sb.Defs.small(ds, real, plain), es):
  match ds es h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} h:
      Empty.absurd(Hd.Heads(ds, es), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(Sb.Defs.small(ds, real, plain), es), h)
    case Con{Bk.Def{+k, +T, +v, False{}}, +rest} Con{Bk.Def{_, +U, +w, +p}, +more} Tuple{ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}:
      -t2 = Sb.Defs.small(rest, real, plain)
      -t1 = Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, False{})
      %ek : Hd.Heads(Con{t1, t2}, Con{Bk.Def{_, U, w, p}, more})
      %eT : Hd.Heads(Con{t1, t2}, Con{Bk.Def{k, _, w, p}, more})
      %eo : Hd.Heads(Con{t1, t2}, Con{Bk.Def{k, T, w, _}, more})
      body(Bool.not(Y.Marks.has(k, real)), False{}, plain, k, T, v, w, ev, {==}, t2, more, heads(rest, more, real, plain, h, e))
    case Con{Bk.Def{+k, +T, +v, True{}}, +rest} Con{Bk.Def{_, +U, +w, +p}, +more} Tuple{ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}:
      +t6 = Y.Marks.has(k, real)
      -t5 = Sb.Defs.small(rest, real, plain)
      -t4 = Sb.Defs.is_open(rest, real)
      -t3 = Sl.Def.headed(Bool.not(t6), plain, k, T, v, True{})
      %ek : Hd.Heads(Con{t3, t5}, Con{Bk.Def{_, U, w, p}, more})
      %eT : Hd.Heads(Con{t3, t5}, Con{Bk.Def{k, _, w, p}, more})
      %eo : Hd.Heads(Con{t3, t5}, Con{Bk.Def{k, T, w, _}, more})
      +z = By.bool(t6, b => @h2: K.No(Bool.or(b, t4)) -> K.P2(K.No(Bool.not(Bool.not(b))), K.No(t4)), h2 => K.ft(K.P2(K.No(True{}), K.No(t4)), h2), h2 => ({==}, h2))(e)
      body(Bool.not(t6), True{}, plain, k, T, v, w, ev, K.p2.fst(K.No(Bool.not(Bool.not(t6))), K.No(t4), z), t5, more,
        heads(rest, more, real, plain, h, K.p2.snd(K.No(Bool.not(Bool.not(t6))), K.No(t4), z)))
