import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../turns.bend as T
import ./heads_typed.bend as Hd
import ./solver_checks.bend as Sc
import ./solver_fill.bend as Fi
import ./part_known.bend as Pk
import ./sealed.bend as Se
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/split.bend as By

# A book but for its flags
# ========================
#
# What is known of a def stays known when no def of the book is opaque any more, and when nothing changes. So it stays known
# in the book that the core gets for a try: its defs with no head are the same, or none of them is opaque.

def Bare(ds: Fi.Defs()) -> Fi.Defs():
  match ds:
    case Nil{}:
      ds
    case Con{Bk.Def{k, T, v, _}, rest}:
      Con{Bk.Def{k, T, v, False{}}, Bare(rest)}

def bare_keep(ds: Fi.Defs(), +js: Fi.Names()) -> {Bare(D.Defs.keep(ds, js)) == D.Defs.keep(Bare(ds), js) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(js, k), b => {Bare(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, js))) == D.Defs.keep.if(b, Bk.Def{k, T, v, False{}}, D.Defs.keep(Bare(rest), js)) : Fi.Defs()}, Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Bare(D.Defs.keep(rest, js)), D.Defs.keep(Bare(rest), js), bare_keep(rest, js)), bare_keep(rest, js))

def bare_kept(ds: Fi.Defs(), i: Nat, +js: Fi.Names()) -> {Pb.kept(Bare(ds), i, js) == Pb.kept(ds, i, js) : Bool}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{_, _, _, _}, _} 0n:
      {==}
    case Con{Bk.Def{_, _, _, _}, +rest} 1n+j:
      bare_kept(rest, j, js)

def bare_rank(ds: Fi.Defs(), i: Nat, +js: Fi.Names()) -> {Pb.rank(Bare(ds), i, js) == Pb.rank(ds, i, js) : Nat}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{_, _, _, _}, _} 0n:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest} 1n+(+j):
      Equal.cong(Nat, Nat, n => Pb.rank.if(Th.Names.has(js, k), n), Pb.rank(Bare(rest), j, js), Pb.rank(rest, j, js), bare_rank(rest, j, js))

def bare_within(ds: Fi.Defs(), +js: Fi.Names()) -> {Sl.Defs.within(Bare(ds), js) == Sl.Defs.within(ds, js) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      Equal.cong(Bool, Bool, b => Bool.and(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), b), Sl.Defs.within(Bare(rest), js), Sl.Defs.within(rest, js), bare_within(rest, js))

def to_bare(x: Fi.Defs(), a: Fi.Defs(), h: Hd.Heads(x, a)) -> Hd.Heads(x, Bare(a)):
  match x a h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} h:
      Empty.absurd(Hd.Heads(x, Bare(a)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(x, a), h)
    case Con{Bk.Def{_, _, _, _}, +r} Con{Bk.Def{_, _, _, _}, +r2} Tuple{ek, Tuple{eT, Tuple{hb, h}}}:
      (ek, eT, hb, to_bare(r, r2, h))

def sealed_bare(ds: Fi.Defs()) -> {Bare(ds) == Se.Sealed(Bare(ds)) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Bare(rest), Se.Sealed(Bare(rest)), sealed_bare(rest))

def knowns_bare(+ds: Fi.Defs(), rest: Fi.Defs(), +i: Nat, x: Sp.Knowns(ds, i, rest)) -> Sp.Knowns(Bare(ds), i, Bare(rest)):
  match rest x:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, +more} Sp.And{x, xs}:
      Sp.And{{\{Sp.Known: +bs => +j => +ks => +js => f => kb => kd => er => +small => closed => _ => Sp.Known{bs, j, ks, js, f, kb, (%Equal.sym(Bool, Pb.kept(Bare(ds), i, js), Pb.kept(ds, i, js), bare_kept(ds, i, js)) : {_ == True{} : Bool}; kd), (%Equal.sym(Nat, Pb.rank(Bare(ds), i, js), Pb.rank(ds, i, js), bare_rank(ds, i, js)) : {Pb.rank(bs, j, ks) == _ : Nat}; er), (%bare_keep(ds, js) : Hd.Heads(D.Defs.keep(bs, ks), _); to_bare(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), small)), closed, Se.Seal.whole{(%bare_keep(ds, js) : Hd.Heads(D.Defs.keep(bs, ks), Se.Sealed(_)); %sealed_bare(D.Defs.keep(ds, js)) : Hd.Heads(D.Defs.keep(bs, ks), _); to_bare(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), small))}}; \{}} : @x2: Sp.Known<ds, i> -> Sp.Known<Bare(ds), i>}(x), knowns_bare(ds, more, 1n+i, xs)}

# the defs, with no opaque one when plain says so
def Flat(plain: Bool, ds: Fi.Defs()) -> Fi.Defs():
  match plain:
    case True{}:
      Bare(ds)
    case False{}:
      ds

def flat_piece(plain: Bool, +a: Fi.Defs(), +ks: Fi.Names(), x: Sp.Piece<ks, a>) -> Sp.Piece<ks, Flat(plain, a)>:
  match plain x:
    case True{} Sp.Piece{closed, all}:
      Sp.Piece{(%Equal.sym(Bool, Sl.Defs.within(Bare(a), ks), Sl.Defs.within(a, ks), bare_within(a, ks)) : {_ == plain : Bool}; closed), knowns_bare(a, a, 0n, all)}
    case False{} x:
      x

def headed_if(b: Bool, h: Bool, +plain: Bool, +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), eh: {b == True{} : Bool} -> {h == False{} : Bool}, e: {Flat(plain, x) == y : Fi.Defs()}) ->
  {Flat(plain, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == D.Defs.keep.if(b, Sl.Def.headed(h, plain, k, T, v, o), y) : Fi.Defs()}:
  match b h:
    case False{} _:
      e
    case True{} False{}:
      By.bool(plain, plain2 => @e2: {Flat(plain2, x) == y : Fi.Defs()} -> {Flat(plain2, Con{Bk.Def{k, T, v, o}, x}) == Con{Bk.Def{k, T, v, Bool.and(Bool.not(plain2), o)}, y} : Fi.Defs()}, e2 => Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Bare(x), y, e2), e2 => Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, o}, r}, x, y, e2))(e)
    case True{} True{}:
      K.ft({Flat(plain, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == D.Defs.keep.if(b, Sl.Def.headed(b, plain, k, T, v, o), y) : Fi.Defs()}, eh({==}))

def keep_headed(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool, +js: Fi.Names(), +ap: {Sl.Names.apart(js, hs) == True{} : Bool}) -> {Flat(plain, D.Defs.keep(ds, js)) == D.Defs.keep(Sl.Defs.headed(ds, hs, plain), js) : Fi.Defs()}:
  match ds:
    case Nil{}:
      By.bool(plain, plain2 => {Flat(plain2, Nil{}) == Nil{} : Fi.Defs()}, {==}, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Fi.Defs(), D.Defs.keep(Con{Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, v, o), Sl.Defs.headed(rest, hs, plain)}, js), D.Defs.keep.if(Th.Names.has(js, k), Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, v, o), D.Defs.keep(Sl.Defs.headed(rest, hs, plain), js)),
        By.bool(Th.Names.has(hs, k), b => {D.Defs.keep(Con{Sl.Def.headed(b, plain, k, T, v, o), Sl.Defs.headed(rest, hs, plain)}, js) == D.Defs.keep.if(Th.Names.has(js, k), Sl.Def.headed(b, plain, k, T, v, o), D.Defs.keep(Sl.Defs.headed(rest, hs, plain), js)) : Fi.Defs()}, {==}, {==})) : {Flat(plain, D.Defs.keep(ds, js)) == _ : Fi.Defs()}
      headed_if(Th.Names.has(js, k), Th.Names.has(hs, k), plain, k, T, v, o, D.Defs.keep(rest, js), D.Defs.keep(Sl.Defs.headed(rest, hs, plain), js), h => Sc.apart_no(js, hs, k, ap, h), keep_headed(rest, hs, plain, js, ap))

def keep_app(a: Fi.Defs(), +b: Fi.Defs(), +js: Fi.Names()) -> {D.Defs.keep(List.append(&2, Bk.Def, a, b), js) == List.append(&2, Bk.Def, D.Defs.keep(a, js), D.Defs.keep(b, js)) : Fi.Defs()}:
  match a:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(js, k), b2 => {D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(List.append(&2, Bk.Def, rest, b), js)) == List.append(&2, Bk.Def, D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(rest, js)), D.Defs.keep(b, js)) : Fi.Defs()}, Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, o}, r}, D.Defs.keep(List.append(&2, Bk.Def, rest, b), js), List.append(&2, Bk.Def, D.Defs.keep(rest, js), D.Defs.keep(b, js)), keep_app(rest, b, js)), keep_app(rest, b, js))

# A name that is longer than the others
# -------------------------------------

def of_length(n: Nat) -> {List.length(&2, Word(8n), V.Name.of(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), V.Name.of(m)), m, of_length(m))

def Le(+a: Nat, +b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def longer_k(k: List<&2, Word(8n)>, n: Nat) -> Le(List.length(&2, Word(8n), k), V.Name.longer(k, n)):
  match k n:
    case Nil{} n:
      K.le.of_zero(n)
    case Con{_, rest} 0n:
      longer_k(rest, 0n)
    case Con{_, rest} 1n+m:
      longer_k(rest, m)

def longer_n(k: List<&2, Word(8n)>, n: Nat) -> Le(n, V.Name.longer(k, n)):
  match k n:
    case Nil{} +n:
      K.le.refl(n)
    case Con{_, +rest} 0n:
      K.le.of_zero(1n+V.Name.longer(rest, 0n))
    case Con{_, rest} 1n+m:
      longer_n(rest, m)

# no name is longer than the longest one
def long(ks: Fi.Names(), +k: Fi.Name(), hk: Fi.Has(ks, k)) -> Le(List.length(&2, Word(8n), k), T.Names.longest(ks)):
  match ks:
    case Nil{}:
      K.ff(Le(List.length(&2, Word(8n), k), 0n), hk)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> Le(List.length(&2, Word(8n), k), V.Name.longer(j, T.Names.longest(rest))), eb => h2 => (%Np.name.eq(j, k, eb) : Le(List.length(&2, Word(8n), _), V.Name.longer(j, T.Names.longest(rest))); longer_k(j, T.Names.longest(rest))), eb => h2 => K.le.trans(List.length(&2, Word(8n), k), T.Names.longest(rest), V.Name.longer(j, T.Names.longest(rest)), long(rest, k, h2), longer_n(j, T.Names.longest(rest))))(hk)

def no_le(-G: Type, l: Nat, h: Le(1n+l, l)) -> G:
  match l:
    case 0n:
      K.ff(G, h)
    case 1n+p:
      no_le(G, p, h)

def too_long(b: Bool, +ks: Fi.Names(), +n: Nat, eb: {Th.Names.has(ks, V.Name.of(n)) == b : Bool}, hn: {Nat.is_lt(T.Names.longest(ks), n) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +l = T.Names.longest(ks)
      no_le({b == False{} : Bool}, l, K.le.trans(1n+l, n, l, K.lt.le(l, n, hn), (%of_length(n) : Le(_, l); long(ks, V.Name.of(n), eb))))
