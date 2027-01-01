import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../rest.bend as Y
import ../small.bend as Sb
import ./heads_typed.bend as Hd
import ./small.bend as Sm
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# A small book where no opaque def has its body
# =============================================
#
# Then each opaque def is a head there. So a def that the core accepts in it is good with any bodies for the opaque defs.

# Parts
# -----

def kept_if(b: Bool, +k: Ctx.Name(), +j: Ctx.Name(), +T: Bk.Term, +U: Bk.Term, +v: Bk.Term, +w: Bk.Term, +o: Bool, +p: Bool, -r: Ctx.Defs(), -s: Ctx.Defs(), +ek: {k == j : Ctx.Name()}, eT: {T == U : Bk.Term}, eo: {o == p : Bool}, ev: L.Body.Kept(o, v, w), h: L.Defs.Resealed(r, s)) -> L.Defs.Resealed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), D.Defs.keep.if(b, Bk.Def{j, U, w, p}, s)):
  match b:
    case True{}: (ek, (eT, (eo, (ev, h))))
    case False{}: h

# the same parts of the two books
def kept(ds: Ctx.Defs(), es: Ctx.Defs(), +ks: Ctx.Names(), h: L.Defs.Resealed(ds, es)) -> L.Defs.Resealed(D.Defs.keep(ds, ks), D.Defs.keep(es, ks)):
  match ds es h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{d, more} h: Empty.absurd(L.Defs.Resealed(Nil{}, D.Defs.keep(Con{d, more}, ks)), h)
    case Con{d, rest} Nil{} h: Empty.absurd(L.Defs.Resealed(D.Defs.keep(Con{d, rest}, ks), Nil{}), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{+j, +U, +w, +p}, +more} Tuple{+ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}: %ek : L.Defs.Resealed(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{_, U, w, p}, D.Defs.keep(more, ks))); kept_if(Th.Names.has(ks, k), k, k, T, U, v, w, o, p, D.Defs.keep(rest, ks), D.Defs.keep(more, ks), {==}, eT, eo, ev, kept(rest, more, ks, h))

# The heads
# ---------

def body(b: Bool, o: Bool, -plain: Bool, -k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -w: Bk.Term, ev: L.Body.Kept(o, v, w), h: Bo.False(Bool.and(o, Bool.not(b))), -r: Ctx.Defs(), -r2: Ctx.Defs(), ih: Hd.Heads(r, r2)) -> Hd.Heads(Con{Sl.Def.headed(b, plain, k, T, v, o), r}, Con{Bk.Def{k, T, w, o}, r2}):
  match b o:
    case True{} True{}: ({==}, ({==}, (Hd.BodyOf.head{{==}}, ih)))
    case True{} False{}: ({==}, ({==}, (Hd.BodyOf.head{{==}}, ih)))
    case False{} False{}: ({==}, ({==}, (Hd.BodyOf.same{ev}, ih)))
    case False{} True{}: K.ft(Hd.Heads(Con{Sl.Def.headed(False{}, plain, k, T, v, True{}), r}, Con{Bk.Def{k, T, w, True{}}, r2}), h)

def open_true(ds: Ctx.Defs(), -real: Ctx.Marks()) -> Bo.True(Sb.Defs.is_open.go(ds, True{}, real)):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{_, _, _, False{}}, _}: {==}
    case Con{Bk.Def{_, _, _, True{}}, _}: {==}

def not_open(b: Bool, r: Ctx.Defs(), -real: Ctx.Marks(), h: Bo.False(Sb.Defs.is_open.go(r, b, real))) -> K.P2(Bo.False(Bool.not(Bool.not(b))), Bo.False(Sb.Defs.is_open(r, real))):
  match b:
    case True{}: K.ft(K.P2(Bo.False(True{}), Bo.False(Sb.Defs.is_open(r, real))), Equal.trans(Bool, True{}, Sb.Defs.is_open.go(r, True{}, real), False{}, Equal.sym(Bool, Sb.Defs.is_open.go(r, True{}, real), True{}, open_true(r, real)), h))
    case False{}: ({==}, h)

def heads(ds: Ctx.Defs(), es: Ctx.Defs(), +real: Ctx.Marks(), +plain: Bool, h: L.Defs.Resealed(ds, es), +e: Bo.False(Sb.Defs.is_open(ds, real))) -> Hd.Heads(Sb.Defs.small(ds, real, plain), es):
  match ds es h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{d, more} h: Empty.absurd(Hd.Heads(Nil{}, Con{d, more}), h)
    case Con{d, rest} Nil{} h: Empty.absurd(Hd.Heads(Sb.Defs.small(Con{d, rest}, real, plain), Nil{}), h)
    case Con{Bk.Def{+k, +T, +v, False{}}, +rest} Con{Bk.Def{+j, +U, +w, +p}, +more} Tuple{ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}: %ek : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, False{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{_, U, w, p}, more}); %eT : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, False{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{k, _, w, p}, more}); %eo : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, False{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{k, T, w, _}, more}); body(Bool.not(Y.Marks.has(k, real)), False{}, plain, k, T, v, w, ev, {==}, Sb.Defs.small(rest, real, plain), more, heads(rest, more, real, plain, h, e))
    case Con{Bk.Def{+k, +T, +v, True{}}, +rest} Con{Bk.Def{+j, +U, +w, +p}, +more} Tuple{ek, Tuple{eT, Tuple{eo, Tuple{ev, h}}}}:
      %ek : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, True{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{_, U, w, p}, more})
      %eT : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, True{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{k, _, w, p}, more})
      %eo : Hd.Heads(Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, True{}), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{k, T, w, _}, more})
      +z = not_open(Y.Marks.has(k, real), rest, real, e)
      body(Bool.not(Y.Marks.has(k, real)), True{}, plain, k, T, v, w, ev, K.p2.fst(Bo.False(Bool.not(Bool.not(Y.Marks.has(k, real)))), Bo.False(Sb.Defs.is_open(rest, real)), z), Sb.Defs.small(rest, real, plain), more, heads(rest, more, real, plain, h, K.p2.snd(Bo.False(Bool.not(Bool.not(Y.Marks.has(k, real)))), Bo.False(Sb.Defs.is_open(rest, real)), z)))

# a def that the core accepts in the small book of ds is good in es
def small(+ds: Ctx.Defs(), +es: Ctx.Defs(), +ks: Ctx.Names(), +real: Ctx.Marks(), +k: Ctx.Name(), +j: Nat, h: L.Defs.Resealed(ds, es), e: Bo.False(Sb.Defs.is_open(D.Defs.keep(ds, ks), real)), f: L.Found<Sb.Defs.made(D.Defs.keep(ds, ks), real), j>, at: {Sb.Small.at(Sb.Defs.made(D.Defs.keep(ds, ks), real), k) == Some{j} : Maybe<&2, Nat>}) -> Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(es, k) == Some{i} : Maybe<&2, Nat>}, _ => L.Good<es, i>>>:
  Sm.kept_go(Sb.Defs.made(D.Defs.keep(ds, ks), real), j, es, ks, k, f, heads(D.Defs.keep(ds, ks), D.Defs.keep(es, ks), real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real), kept(ds, es, ks, h), e), at)
