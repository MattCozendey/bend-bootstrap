# arrays: states and new blocks
# =============================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_tree.bend as At

# States
# ------

# the engine has given some of its answers
def Drops(oks: List<&2, Bool>, +ans: List<&2, Bool>) -> Data:
  match oks:
    case Nil{}:
      {ans == Nil{} : List<&2, Bool>}
    case Con{+x, +rest}:
      Sp.Alt({ans == Con{x, rest} : List<&2, Bool>}, Drops(rest, ans))

# only the word for the memory of arrays may differ
def Only(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  Sp.Alt({n == m : List<&2, Nt.Wd>}, Hp.Ex(Nt.Wd, f => {n == Nt.Wds.set(m, Nt.Flat.at(), f) : List<&2, Nt.Wd>}))

# what a function of arrays may change
def Moves(s: Nt.State, t: Nt.State) -> Data:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans}:
      Sp.And(Only(m, n), Sp.And({hs == gs : List<&2, Nt.Wd>}, Sp.And({pages2 == pages : Nat}, Sp.And({max2 == max : Nat}, Drops(oks, ans)))))

def drops.refl(oks: List<&2, Bool>) -> Drops(oks, oks):
  match oks:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

def drops.trans(oks: List<&2, Bool>, +ans: List<&2, Bool>, +more: List<&2, Bool>, a: Drops(oks, ans), b: Drops(ans, more)) -> Drops(oks, more):
  match oks a:
    case Nil{} e:
      %e : Drops(_, more)
      b
    case Con{+x, +rest} Inl{e}:
      %e : Drops(_, more)
      b
    case Con{+x, +rest} Inr{a0}:
      Inr{drops.trans(rest, ans, more, a0, b)}

def only.trans(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Only(m, n), b: Only(n, o)) -> Only(m, o):
  match a b:
    case a0 Inl{e}:
      %Equal.sym(List<&2, Nt.Wd>, o, n, e) : Only(m, _)
      a0
    case Inl{e} Inr{b0}:
      Inr{(%e : Hp.Ex(Nt.Wd, f => {o == Nt.Wds.set(_, Nt.Flat.at(), f) : List<&2, Nt.Wd>}); b0)}
    case Inr{Tuple{+f, e}} Inr{Tuple{+g, h}}:
      Inr{(g, Equal.trans(List<&2, Nt.Wd>, o, Nt.Wds.set(n, Nt.Flat.at(), g), Nt.Wds.set(m, Nt.Flat.at(), g), h,
        (%Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : {Nt.Wds.set(_, Nt.Flat.at(), g) == Nt.Wds.set(m, Nt.Flat.at(), g) : List<&2, Nt.Wd>}; Ao.set.set(m, Nt.Flat.at(), f, g))))}

def moves.refl(s: Nt.State) -> Moves(s, s):
  match s:
    case Nt.State{_, _, _, _, +oks}:
      (Inl{{==}}, ({==}, ({==}, ({==}, drops.refl(oks)))))

def moves.trans(s: Nt.State, t: Nt.State, u: Nt.State, a: Moves(s, t), b: Moves(t, u)) -> Moves(s, u):
  match s t u a b:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans} Nt.State{+o, +js, +pages3, +max3, +more} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}:
      (only.trans(m, n, o, a1, b1), (Equal.trans(List<&2, Nt.Wd>, js, hs, gs, b2, a2), (Equal.trans(Nat, pages3, pages2, pages, b3, a3), (Equal.trans(Nat, max3, max2, max, b4, a4), drops.trans(oks, ans, more, a5, b5)))))

def moves.with(s: Nt.State, +f: Nt.Wd) -> Moves(s, Ao.With(s, f)):
  match s:
    case Nt.State{_, _, _, _, +oks}:
      (Inr{(f, {==})}, ({==}, ({==}, ({==}, drops.refl(oks)))))

# The run of a function
# ---------------------

# the word w and the directory xs of the state t come from the run r in the state s with the directory ds
def Turned(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +r: Nt.Res, +w: Nt.Wd, +t: Nt.State, +xs: List<&2, A.Blk>) -> Data:
  Sp.And({r == Nt.Res.ret{w, t} : Nt.Res}, Sp.And(Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), A.Dir.after(ds, xs))))

# the memory of arrays has at most the pages that an address can name
def flat.cap(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), h: A.Flat.is(f, ds, max)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  (_, (_, (_, (_, (_, le))))) = h
  +pages = Nt.Flat.pages(f)
  +e = {{==} : {Nat.mul(pages, Nt.Page.words()) == A.Flat.end(f) : Nat}}
  %e : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), pages, K.le.trans(pages, max, U32.to_nat(Sp.Pages.most()), le, most))
