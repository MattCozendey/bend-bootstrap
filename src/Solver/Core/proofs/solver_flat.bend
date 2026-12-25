import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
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
import ../../../Compiler/Names/proof.bend as Np

# A book but for its flags
# ========================
#
# What is known of a def does not depend on the flags, so it stays known in the book that the core gets for a try: there
# the defs with no head have at most other flags.

def Bare(ds: Fi.Defs()) -> Fi.Defs():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, _}, rest}:
      Con{Bk.Def{k, T, v, False{}}, Bare(rest)}

def bare_keep_if(b: Bool, +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), e: {Bare(x) == y : Fi.Defs()}) -> {Bare(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == D.Defs.keep.if(b, Bk.Def{k, T, v, False{}}, y) : Fi.Defs()}:
  match b:
    case True{}:
      Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Bare(x), y, e)
    case False{}:
      e

def bare_keep(ds: Fi.Defs(), +js: Fi.Names()) -> {Bare(D.Defs.keep(ds, js)) == D.Defs.keep(Bare(ds), js) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      bare_keep_if(Th.Names.has(js, k), k, T, v, o, D.Defs.keep(rest, js), D.Defs.keep(Bare(rest), js), bare_keep(rest, js))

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
      Empty.absurd(Hd.Heads(Nil{}, Bare(a)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(x, Nil{}), h)
    case Con{Bk.Def{_, _, _, _}, +r} Con{Bk.Def{_, _, _, _}, +r2} Tuple{ek, Tuple{eT, Tuple{hb, h}}}:
      (ek, eT, hb, to_bare(r, r2, h))

def of_bare(x: Fi.Defs(), a: Fi.Defs(), h: Hd.Heads(x, Bare(a))) -> Hd.Heads(x, a):
  match x a h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{Bk.Def{_, _, _, _}, _} h:
      Empty.absurd(Hd.Heads(Nil{}, a), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(x, Nil{}), h)
    case Con{Bk.Def{_, _, _, _}, +r} Con{Bk.Def{_, _, _, _}, +r2} Tuple{ek, Tuple{eT, Tuple{hb, h}}}:
      (ek, eT, hb, of_bare(r, r2, h))

def known_bare(+ds: Fi.Defs(), +i: Nat, x: Sp.Known<ds, i>) -> Sp.Known<Bare(ds), i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, f, kb, kd, er, small, closed}:
      Sp.Known{bs, j, ks, js, f, kb, (%Equal.sym(Bool, Pb.kept(Bare(ds), i, js), Pb.kept(ds, i, js), bare_kept(ds, i, js)) : {_ == True{} : Bool}; kd),
        (%Equal.sym(Nat, Pb.rank(Bare(ds), i, js), Pb.rank(ds, i, js), bare_rank(ds, i, js)) : {Pb.rank(bs, j, ks) == _ : Nat}; er), (%bare_keep(ds, js) : Hd.Heads(D.Defs.keep(bs, ks), _); to_bare(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), small)), closed}

def bare_known(+ds: Fi.Defs(), +i: Nat, x: Sp.Known<Bare(ds), i>) -> Sp.Known<ds, i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, f, kb, kd, er, small, closed}:
      Sp.Known{bs, j, ks, js, f, kb, (%bare_kept(ds, i, js) : {_ == True{} : Bool}; kd), (%bare_rank(ds, i, js) : {Pb.rank(bs, j, ks) == _ : Nat}; er),
        of_bare(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), (%Equal.sym(Fi.Defs(), Bare(D.Defs.keep(ds, js)), D.Defs.keep(Bare(ds), js), bare_keep(ds, js)) : Hd.Heads(D.Defs.keep(bs, ks), _); small)), closed}

def knowns_bare(+ds: Fi.Defs(), rest: Fi.Defs(), +i: Nat, x: Sp.Knowns(ds, i, rest)) -> Sp.Knowns(Bare(ds), i, Bare(rest)):
  match rest x:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, +more} Sp.And{x, xs}:
      Sp.And{known_bare(ds, i, x), knowns_bare(ds, more, 1n+i, xs)}

def bare_knowns(+ds: Fi.Defs(), rest: Fi.Defs(), +i: Nat, x: Sp.Knowns(Bare(ds), i, Bare(rest))) -> Sp.Knowns(ds, i, rest):
  match rest x:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, +more} Sp.And{x, xs}:
      Sp.And{bare_known(ds, i, x), bare_knowns(ds, more, 1n+i, xs)}

# a piece is one with any flags
def piece(+a: Fi.Defs(), +b: Fi.Defs(), +ks: Fi.Names(), +e: {Bare(a) == Bare(b) : Fi.Defs()}, x: Sp.Piece<ks, a>) -> Sp.Piece<ks, b>:
  match x:
    case Sp.Piece{closed, all}:
      Sp.Piece{(%bare_within(b, ks) : {_ == True{} : Bool}; %e : {Sl.Defs.within(_, ks) == True{} : Bool}; %Equal.sym(Bool, Sl.Defs.within(Bare(a), ks), Sl.Defs.within(a, ks), bare_within(a, ks)) : {_ == True{} : Bool}; closed),
        bare_knowns(b, b, 0n, (%e : Sp.Knowns(_, 0n, _); knowns_bare(a, a, 0n, all)))}

# The book of the core
# --------------------

def headed_if(b: Bool, h: Bool, -plain: Bool, +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), eh: {b == True{} : Bool} -> {h == False{} : Bool}, e: {Bare(x) == Bare(y) : Fi.Defs()}) ->
  {Bare(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == Bare(D.Defs.keep.if(b, Sl.Def.headed(h, plain, k, T, v, o), y)) : Fi.Defs()}:
  match b h:
    case False{} _:
      e
    case True{} False{}:
      Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Bare(x), Bare(y), e)
    case True{} True{}:
      K.ft({Bare(D.Defs.keep.if(True{}, Bk.Def{k, T, v, o}, x)) == Bare(D.Defs.keep.if(True{}, Sl.Def.headed(True{}, plain, k, T, v, o), y)) : Fi.Defs()}, eh({==}))

def keep_headed_if(b: Bool, +js: Fi.Names(), +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +plain: Bool, -rest: Fi.Defs()) -> {D.Defs.keep(Con{Sl.Def.headed(b, plain, k, T, v, o), rest}, js) == D.Defs.keep.if(Th.Names.has(js, k), Sl.Def.headed(b, plain, k, T, v, o), D.Defs.keep(rest, js)) : Fi.Defs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def keep_headed(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool, +js: Fi.Names(), +ap: {Sl.Names.apart(js, hs) == True{} : Bool}) -> {Bare(D.Defs.keep(ds, js)) == Bare(D.Defs.keep(Sl.Defs.headed(ds, hs, plain), js)) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Fi.Defs(), D.Defs.keep(Con{Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, v, o), Sl.Defs.headed(rest, hs, plain)}, js), D.Defs.keep.if(Th.Names.has(js, k), Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, v, o), D.Defs.keep(Sl.Defs.headed(rest, hs, plain), js)),
        keep_headed_if(Th.Names.has(hs, k), js, k, T, v, o, plain, Sl.Defs.headed(rest, hs, plain))) : {Bare(D.Defs.keep(Con{Bk.Def{k, T, v, o}, rest}, js)) == Bare(_) : Fi.Defs()}
      headed_if(Th.Names.has(js, k), Th.Names.has(hs, k), plain, k, T, v, o, D.Defs.keep(rest, js), D.Defs.keep(Sl.Defs.headed(rest, hs, plain), js), h => Sc.apart_no(js, hs, k, ap, h), keep_headed(rest, hs, plain, js, ap))

def app_if(b: Bool, +d: Bk.Def, -x: Fi.Defs(), -y: Fi.Defs(), -z: Fi.Defs(), e: {x == List.append(&2, Bk.Def, y, z) : Fi.Defs()}) -> {D.Defs.keep.if(b, d, x) == List.append(&2, Bk.Def, D.Defs.keep.if(b, d, y), z) : Fi.Defs()}:
  match b:
    case True{}:
      Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{d, r}, x, List.append(&2, Bk.Def, y, z), e)
    case False{}:
      e

def keep_app(a: Fi.Defs(), +b: Fi.Defs(), +js: Fi.Names()) -> {D.Defs.keep(List.append(&2, Bk.Def, a, b), js) == List.append(&2, Bk.Def, D.Defs.keep(a, js), D.Defs.keep(b, js)) : Fi.Defs()}:
  match a:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      app_if(Th.Names.has(js, k), Bk.Def{k, T, v, o}, D.Defs.keep(List.append(&2, Bk.Def, rest, b), js), D.Defs.keep(rest, js), D.Defs.keep(b, js), keep_app(rest, b, js))

def app_nil(a: Fi.Defs()) -> {List.append(&2, Bk.Def, a, Nil{}) == a : Fi.Defs()}:
  match a:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(Fi.Defs(), Fi.Defs(), r => Con{d, r}, List.append(&2, Bk.Def, rest, Nil{}), rest, app_nil(rest))

# The names of the types of the goals
# -----------------------------------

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

def long_if(b: Bool, +j: Fi.Name(), +k: Fi.Name(), -m: Bool, +n: Nat, eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, m) == True{} : Bool}, go: {m == True{} : Bool} -> Le(List.length(&2, Word(8n), k), n)) -> Le(List.length(&2, Word(8n), k), V.Name.longer(j, n)):
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : Le(List.length(&2, Word(8n), _), V.Name.longer(j, n))
      longer_k(j, n)
    case False{}:
      K.le.trans(List.length(&2, Word(8n), k), n, V.Name.longer(j, n), go(h), longer_n(j, n))

# no name is longer than the longest one
def long(ks: Fi.Names(), +k: Fi.Name(), hk: Fi.Has(ks, k)) -> Le(List.length(&2, Word(8n), k), T.Names.longest(ks)):
  match ks:
    case Nil{}:
      K.ff(Le(List.length(&2, Word(8n), k), 0n), hk)
    case Con{+j, +rest}:
      long_if(Sd.Name.is_eq(j, k), j, k, Th.Names.has(rest, k), T.Names.longest(rest), {==}, hk, h => long(rest, k, h))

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
      no_le({True{} == False{} : Bool}, l, K.le.trans(1n+l, n, l, K.lt.le(l, n, hn), (%of_length(n) : Le(_, l); long(ks, V.Name.of(n), eb))))

def types_if(b: Bool, -d: Bk.Def, -x: Fi.Defs(), e: {b == False{} : Bool}, h: {x == Nil{} : Fi.Defs()}) -> {D.Defs.keep.if(b, d, x) == Nil{} : Fi.Defs()}:
  match b:
    case False{}:
      h
    case True{}:
      K.ft({Con{d, x} == Nil{} : Fi.Defs()}, e)

# js: some of the names ks
def types_out(new: List<&2, Sh.New>, +n: Nat, +ks: Fi.Names(), +js: Fi.Names(), +hw: {Th.Names.within(js, ks) == True{} : Bool}, +hn: {Nat.is_lt(T.Names.longest(ks), n) == True{} : Bool}) -> {D.Defs.keep(T.Goals.types(new, n), js) == Nil{} : Fi.Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{Bk.Def{_, +Q, _, _}, _}, +rest}:
      +k = V.Name.of(n)
      types_if(Th.Names.has(js, k), Bk.Def{k, Th.Term.T1(), Q, False{}}, D.Defs.keep(T.Goals.types(rest, 1n+n), js), Fi.not_in(js, ks, k, Th.Names.has(js, k), {==}, too_long(Th.Names.has(ks, k), ks, n, {==}, hn), h => Pk.within_has(js, ks, k, hw, h)),
        types_out(rest, 1n+n, ks, js, hw, K.lt.succ(T.Names.longest(ks), n, hn)))
