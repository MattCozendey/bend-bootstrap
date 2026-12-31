import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../live.bend as L
import ./meaning.bend as Mg
import ./known_terms.bend as Kt
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nu

# The guards of the core as guards of the kernel
# ==============================================

def Tr(-b: Bool) -> Data:
  Bo.True(b)

def Fa(-b: Bool) -> Data:
  Bo.False(b)

def Bl(-a: Bool, -b: Bool) -> Data:
  {a == b : Bool}

def fst(-A: Data, -B: Data, h: Ar.Both<A, B>) -> A:
  match h:
    case Ar.Both{a, b}: a

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{a, b}: b

# Numbers
# -------

# the number of a U32 is all of it
def u_to(a: U32) -> {U.U(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+w}: Equal.trans(U32, U.U(N.to(Nu.n32(), w)), U32{N.from(Nu.n32(), N.to(Nu.n32(), w))}, U32{w}, N.u32.from(N.to(Nu.n32(), w)), Equal.cong(Word(Nu.n32()), U32, x => U32{x}, N.from(Nu.n32(), N.to(Nu.n32(), w)), w, Q.inc.to(Nu.n32(), w)))

def eq_u(+a: U32, +b: U32) -> Bl(U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b))):
  %u_to(a) : Bl(U32.is_eq(_, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)))
  %u_to(b) : Bl(U32.is_eq(U.U(U32.to_nat(a)), _), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)))
  Equal.cong(Cmp, Bool, Cmp.is_eq, U32.cmp(U.U(U32.to_nat(a)), U.U(U32.to_nat(b))), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U.cmp(U32.to_nat(a), U32.to_nat(b), Dou.fits.u32(a), Dou.fits.u32(b)))

def lt_u(+a: U32, +b: U32) -> Bl(U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b))):
  %u_to(a) : Bl(U32.is_lt(_, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)))
  %u_to(b) : Bl(U32.is_lt(U.U(U32.to_nat(a)), _), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)))
  Equal.cong(Cmp, Bool, Cmp.is_lt, U32.cmp(U.U(U32.to_nat(a)), U.U(U32.to_nat(b))), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U.cmp(U32.to_nat(a), U32.to_nat(b), Dou.fits.u32(a), Dou.fits.u32(b)))

# Paths and patterns
# ------------------

def Steps() -> Data:
  List<&2, Bool>

def pth(p: L.Path) -> Steps:
  match p:
    case L.Path.nil{}: Nil{}
    case L.Path.in{b, up}: Con{b, pth(up)}

def pt(p: L.Pat) -> Lv.Pat:
  match p:
    case L.Pat.hole{}: Lv.Pat.hole{}
    case L.Pat.pair{a, b}: Lv.Pat.pair{pt(a), pt(b)}

def path_same(p: L.Path, q: L.Path) -> Bl(L.Path.same(p, q), Lv.Path.is_eq(pth(p), pth(q))):
  match p q:
    case L.Path.nil{} L.Path.nil{}: {==}
    case L.Path.nil{} L.Path.in{_, _}: {==}
    case L.Path.in{_, _} L.Path.nil{}: {==}
    case L.Path.in{True{}, a} L.Path.in{True{}, b}: path_same(a, b)
    case L.Path.in{False{}, a} L.Path.in{False{}, b}: path_same(a, b)
    case L.Path.in{True{}, a} L.Path.in{False{}, b}: {==}
    case L.Path.in{False{}, a} L.Path.in{True{}, b}: {==}

def path_flip(p: L.Path, q: L.Path) -> Bl(L.Path.same(p, q), Lv.Path.is_eq(pth(q), pth(p))):
  match p q:
    case L.Path.nil{} L.Path.nil{}: {==}
    case L.Path.nil{} L.Path.in{_, _}: {==}
    case L.Path.in{_, _} L.Path.nil{}: {==}
    case L.Path.in{True{}, a} L.Path.in{True{}, b}: path_flip(a, b)
    case L.Path.in{False{}, a} L.Path.in{False{}, b}: path_flip(a, b)
    case L.Path.in{True{}, a} L.Path.in{False{}, b}: {==}
    case L.Path.in{False{}, a} L.Path.in{True{}, b}: {==}

def path_turn(p: L.Path, +acc: L.Path) -> {pth(L.Path.turn(p, acc)) == Lv.Path.reverse(pth(p), pth(acc)) : Steps}:
  match p:
    case L.Path.nil{}: {==}
    case L.Path.in{+b, up}: path_turn(up, L.Path.in{b, acc})

def split_ins(path: L.Path, p: L.Pat) -> {pt(L.Pat.split(path, p)) == Lv.Pat.ins(pth(path), pt(p)) : Lv.Pat}:
  match path p:
    case L.Path.nil{} p: {==}
    case L.Path.in{True{}, +rest} L.Pat.pair{+a, +b}: Equal.cong(Lv.Pat, Lv.Pat, x => Lv.Pat.pair{pt(a), x}, pt(L.Pat.split(rest, b)), Lv.Pat.ins(pth(rest), pt(b)), split_ins(rest, b))
    case L.Path.in{True{}, +rest} L.Pat.hole{}: Equal.cong(Lv.Pat, Lv.Pat, x => Lv.Pat.pair{Lv.Pat.hole{}, x}, pt(L.Pat.split(rest, L.Pat.hole{})), Lv.Pat.ins(pth(rest), Lv.Pat.hole{}), split_ins(rest, L.Pat.hole{}))
    case L.Path.in{False{}, +rest} L.Pat.pair{+a, +b}: Equal.cong(Lv.Pat, Lv.Pat, x => Lv.Pat.pair{x, pt(b)}, pt(L.Pat.split(rest, a)), Lv.Pat.ins(pth(rest), pt(a)), split_ins(rest, a))
    case L.Path.in{False{}, +rest} L.Pat.hole{}: Equal.cong(Lv.Pat, Lv.Pat, x => Lv.Pat.pair{x, Lv.Pat.hole{}}, pt(L.Pat.split(rest, L.Pat.hole{})), Lv.Pat.ins(pth(rest), Lv.Pat.hole{}), split_ins(rest, L.Pat.hole{}))

def if_ins(b: Bool, +path: L.Path, +p: L.Pat) -> {pt(L.Pat.if(b, path, p)) == Lv.Pat.ins.if(b, pth(path), pt(p)) : Lv.Pat}:
  match b:
    case True{}: %path_turn(path, L.Path.nil{}) : {pt(L.Pat.split(L.Path.turn(path, L.Path.nil{}), p)) == Lv.Pat.ins(_, pt(p)) : Lv.Pat}; split_ins(L.Path.turn(path, L.Path.nil{}), p)
    case False{}: {==}

# Tags
# ----

def Pieces() -> Data:
  List<&2, Maybe<&2, Lv.Piece>>

def tg(t: L.Tag) -> Maybe<&2, Lv.Piece>:
  match t:
    case L.Tag.none{}: None{}
    case L.Tag.at{j, p}: Some{Lv.Piece{U32.to_nat(j), pth(p)}}

def tgs(ts: List<&2, L.Tag>) -> Pieces:
  match ts:
    case Nil{}: Nil{}
    case Con{t, rest}: Con{tg(t), tgs(rest)}

# k variables that are not of the case tree, before the others
def Nones(k: Nat, ts: Pieces) -> Pieces:
  match k:
    case 0n: ts
    case 1n+p: Con{None{}, Nones(p, ts)}

def hs(+N: Mg.Names, h: L.Hits) -> List<&2, Lv.Hit>:
  match h:
    case L.Hits.nil{}: Nil{}
    case L.Hits.at{j, p, k, rest}: Con{Lv.Hit{U32.to_nat(j), pth(p), Mg.Names.get(N, k)}, hs(N, rest)}

# each label that was hit is the number of a name
def HitsOk(-N: Mg.Names, h: L.Hits) -> Data:
  match h:
    case L.Hits.nil{}: Unit
    case L.Hits.at{_, _, k, rest}: Ar.Both<Tr(Mg.Names.has(N, k)), HitsOk(N, rest)>

# g under k binders more
def gd(N: Mg.Names, ds: Ctx.Defs(), i: Nat, g: L.Guard, k: Nat) -> Lv.Guard:
  match g:
    case L.Guard{depth, tags, cols, n, hits}: Lv.Guard{ds, i, L.Bools.turn(cols, Nil{}), Nones(k, tgs(tags)), hs(N, hits)}

def gd_bind(-N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, g: L.Guard, -k: Nat) -> {Lv.Guard.bind(gd(N, ds, i, g, k), None{}) == gd(N, ds, i, g, 1n+k) : Lv.Guard}:
  match g:
    case L.Guard{depth, tags, cols, n, hits}: {==}

def gd_tag(-N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, g: L.Guard, -p: L.Tag) -> {Lv.Guard.bind(gd(N, ds, i, g, 0n), tg(p)) == gd(N, ds, i, L.Guard.bind(g, p), 0n) : Lv.Guard}:
  match g:
    case L.Guard{depth, tags, cols, n, hits}: {==}

# Patterns of columns
# -------------------

def pat_nones(k: Nat, -ts: Pieces, +j: Nat, -p: Lv.Pat) -> {Lv.Pat.of_tags(Nones(k, ts), j, p) == Lv.Pat.of_tags(ts, j, p) : Lv.Pat}:
  match k:
    case 0n: {==}
    case 1n+q: pat_nones(q, ts, j, p)

def pat_tags(ts: List<&2, L.Tag>, +j: U32, +p: L.Pat) -> {pt(L.Pat.tags(ts, j, p)) == Lv.Pat.of_tags(tgs(ts), U32.to_nat(j), pt(p)) : Lv.Pat}:
  match ts:
    case Nil{}: {==}
    case Con{L.Tag.none{}, rest}: pat_tags(rest, j, p)
    case Con{L.Tag.at{+i, +path}, +rest}: %eq_u(i, j) : {pt(L.Pat.tags(rest, j, L.Pat.if(U32.is_eq(i, j), path, p))) == Lv.Pat.of_tags(tgs(rest), U32.to_nat(j), Lv.Pat.ins.if(_, pth(path), pt(p))) : Lv.Pat}; %if_ins(U32.is_eq(i, j), path, p) : {pt(L.Pat.tags(rest, j, L.Pat.if(U32.is_eq(i, j), path, p))) == Lv.Pat.of_tags(tgs(rest), U32.to_nat(j), _) : Lv.Pat}; pat_tags(rest, j, L.Pat.if(U32.is_eq(i, j), path, p))

def pat_hits(-N: Mg.Names, h: L.Hits, +j: U32, +p: L.Pat) -> {pt(L.Pat.hits(h, j, p)) == Lv.Pat.of_hits(hs(N, h), U32.to_nat(j), pt(p)) : Lv.Pat}:
  match h:
    case L.Hits.nil{}: {==}
    case L.Hits.at{+i, +path, +k, +rest}: %eq_u(i, j) : {pt(L.Pat.hits(rest, j, L.Pat.if(U32.is_eq(i, j), path, p))) == Lv.Pat.of_hits(hs(N, rest), U32.to_nat(j), Lv.Pat.ins.if(_, pth(path), pt(p))) : Lv.Pat}; %if_ins(U32.is_eq(i, j), path, p) : {pt(L.Pat.hits(rest, j, L.Pat.if(U32.is_eq(i, j), path, p))) == Lv.Pat.of_hits(hs(N, rest), U32.to_nat(j), _) : Lv.Pat}; pat_hits(N, rest, j, L.Pat.if(U32.is_eq(i, j), path, p))

def gd_pat(-N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, g: L.Guard, +k: Nat, +j: U32) -> {pt(L.Guard.pat(g, j)) == Lv.Guard.pat(gd(N, ds, i, g, k), U32.to_nat(j)) : Lv.Pat}:
  match g:
    case L.Guard{+depth, +tags, +cols, +n, +hits}: %Equal.sym(Lv.Pat, Lv.Pat.of_tags(Nones(k, tgs(tags)), U32.to_nat(j), Lv.Pat.hole{}), Lv.Pat.of_tags(tgs(tags), U32.to_nat(j), Lv.Pat.hole{}), pat_nones(k, tgs(tags), U32.to_nat(j), Lv.Pat.hole{})) : {pt(L.Pat.hits(hits, j, L.Pat.tags(tags, j, L.Pat.hole{}))) == Lv.Pat.of_hits(hs(N, hits), U32.to_nat(j), _) : Lv.Pat}; %pat_tags(tags, j, L.Pat.hole{}) : {pt(L.Pat.hits(hits, j, L.Pat.tags(tags, j, L.Pat.hole{}))) == Lv.Pat.of_hits(hs(N, hits), U32.to_nat(j), _) : Lv.Pat}; pat_hits(N, hits, j, L.Pat.tags(tags, j, L.Pat.hole{}))

# Pieces
# ------

def sym_b(-a: Bool, -b: Bool, e: Bl(a, b)) -> Bl(b, a):
  Equal.sym(Bool, a, b, e)

# the index i is one of the k that are not of the case tree, or one of ts
def Past(b: Bool, ts: Pieces, i: Nat) -> Maybe<&2, Lv.Piece>:
  match b:
    case True{}: None{}
    case False{}: Lv.Tags.at(ts, i)

def sub_le(i: Nat, b: Nat) -> Tr(Nat.is_le(Nat.sub(i, b), i)):
  match i b:
    case +i 0n: %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : Tr(Nat.is_le(_, i)); K.le.refl(i)
    case 0n 1n+_: {==}
    case 1n++i 1n++b: K.le.succ(Nat.sub(i, b), i, sub_le(i, b))

def at_nones(k: Nat, +ts: Pieces, i: Nat) -> {Lv.Tags.at(Nones(k, ts), i) == Past(Nat.is_lt(i, k), ts, Nat.sub(i, k)) : Maybe<&2, Lv.Piece>}:
  match k i:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+j: at_nones(p, ts, j)

def tags_get(ts: List<&2, L.Tag>, i: Nat) -> {tg(L.Tags.get(ts, i)) == Lv.Tags.at(tgs(ts), i) : Maybe<&2, Lv.Piece>}:
  match ts i:
    case Nil{} i: {==}
    case Con{t, rest} 0n: {==}
    case Con{t, rest} 1n+p: tags_get(rest, p)

def Gdepth(g: L.Guard) -> U32:
  match g:
    case L.Guard{depth, tags, cols, n, hits}: depth

def Ghits(g: L.Guard) -> L.Hits:
  match g:
    case L.Guard{depth, tags, cols, n, hits}: hits

# l is k binders under g
def Under(-g: L.Guard, -k: Nat, -l: U32) -> Data:
  {U32.to_nat(l) == Nat.add(U32.to_nat(Gdepth(g)), k) : Nat}

def under_sub(+depth: U32, +k: Nat, +l: U32, +h: {U32.to_nat(l) == Nat.add(U32.to_nat(depth), k) : Nat}) -> {U32.sub(l, depth) == U.U(k) : U32}:
  +d = U32.to_nat(depth)
  %u_to(l) : {U32.sub(_, depth) == U.U(k) : U32}
  %u_to(depth) : {U32.sub(U.U(U32.to_nat(l)), _) == U.U(k) : U32}
  %Equal.sym(Nat, U32.to_nat(l), Nat.add(d, k), h) : {U32.sub(U.U(_), U.U(U32.to_nat(depth))) == U.U(k) : U32}
  Equal.trans(U32, U32.sub(U.U(Nat.add(d, k)), U.U(d)), U.U(Nat.sub(Nat.add(d, k), d)), U.U(k), U.sub(Nat.add(d, k), d, K.le.add(d, k)), Equal.cong(Nat, U32, x => U.U(x), Nat.sub(Nat.add(d, k), d), k, K.sub.add(d, k)))

def under_fits(+depth: U32, +k: Nat, +l: U32, +h: {U32.to_nat(l) == Nat.add(U32.to_nat(depth), k) : Nat}) -> Tr(N.fits(Nu.n32(), k)):
  N.fits.part(U32.to_nat(depth), Nu.n32(), k, (%h : Tr(N.fits(Nu.n32(), _)); Dou.fits.u32(l)))

def tag_if(b: Bool, +tags: List<&2, L.Tag>, +i: U32, +k: Nat, +e: {Nat.is_lt(U32.to_nat(i), k) == b : Bool}) -> {tg(L.Tag.if(b, tags, U32.sub(i, U.U(k)))) == Past(b, tgs(tags), Nat.sub(U32.to_nat(i), k)) : Maybe<&2, Lv.Piece>}:
  match b:
    case True{}: {==}
    case False{}:
      +n = U32.to_nat(i)
      %u_to(i) : {tg(L.Tags.get(tags, U32.to_nat(U32.sub(_, U.U(k))))) == Lv.Tags.at(tgs(tags), Nat.sub(n, k)) : Maybe<&2, Lv.Piece>}
      %Equal.sym(U32, U32.sub(U.U(n), U.U(k)), U.U(Nat.sub(n, k)), U.sub(n, k, K.lt.not(n, k, e))) : {tg(L.Tags.get(tags, U32.to_nat(_))) == Lv.Tags.at(tgs(tags), Nat.sub(n, k)) : Maybe<&2, Lv.Piece>}
      %Equal.sym(Nat, U32.to_nat(U.U(Nat.sub(n, k))), Nat.sub(n, k), U321.to.from(Nat.sub(n, k), N.fits.le(Nu.n32(), Nat.sub(n, k), n, sub_le(n, k), Dou.fits.u32(i)))) : {tg(L.Tags.get(tags, _)) == Lv.Tags.at(tgs(tags), Nat.sub(n, k)) : Maybe<&2, Lv.Piece>}
      tags_get(tags, Nat.sub(n, k))

def tag_at(-N: Mg.Names, -ds: Ctx.Defs(), -d: Nat, g: L.Guard, +k: Nat, +l: U32, +i: U32, h: Under(g, k, l)) -> {tg(L.Guard.tag(g, l, i)) == Lv.Tags.at(Lv.Guard.tags(gd(N, ds, d, g, k)), U32.to_nat(i)) : Maybe<&2, Lv.Piece>}:
  match g:
    case L.Guard{+depth, +tags, cols, n, hits}:
      +h = h
      +fk = under_fits(depth, k, l, h)
      %Equal.sym(Maybe<&2, Lv.Piece>, Lv.Tags.at(Nones(k, tgs(tags)), U32.to_nat(i)), Past(Nat.is_lt(U32.to_nat(i), k), tgs(tags), Nat.sub(U32.to_nat(i), k)), at_nones(k, tgs(tags), U32.to_nat(i))) : {tg(L.Tag.if(U32.is_lt(i, U32.sub(l, depth)), tags, U32.sub(i, U32.sub(l, depth)))) == _ : Maybe<&2, Lv.Piece>}
      %Equal.sym(U32, U32.sub(l, depth), U.U(k), under_sub(depth, k, l, h)) : {tg(L.Tag.if(U32.is_lt(i, _), tags, U32.sub(i, _))) == Past(Nat.is_lt(U32.to_nat(i), k), tgs(tags), Nat.sub(U32.to_nat(i), k)) : Maybe<&2, Lv.Piece>}
      %Equal.sym(Bool, U32.is_lt(i, U.U(k)), Nat.is_lt(U32.to_nat(i), k), (%U321.to.from(k, fk) : Bl(U32.is_lt(i, U.U(k)), Nat.is_lt(U32.to_nat(i), _)); lt_u(i, U.U(k))) ) : {tg(L.Tag.if(_, tags, U32.sub(i, U.U(k)))) == Past(Nat.is_lt(U32.to_nat(i), k), tgs(tags), Nat.sub(U32.to_nat(i), k)) : Maybe<&2, Lv.Piece>}
      tag_if(Nat.is_lt(U32.to_nat(i), k), tags, i, k, {==})

def tag_is(t: L.Tag, +j: U32, +p: L.Path) -> Bl(L.Tag.is(t, j, p), Lv.Piece.is(tg(t), U32.to_nat(j), pth(p))):
  match t:
    case L.Tag.none{}: {==}
    case L.Tag.at{+i, +q}: %eq_u(i, j) : Bl(Bool.and(U32.is_eq(i, j), L.Path.same(p, q)), Bool.and(_, Lv.Path.is_eq(pth(q), pth(p)))); %path_flip(p, q) : Bl(Bool.and(U32.is_eq(i, j), L.Path.same(p, q)), Bool.and(U32.is_eq(i, j), _)); {==}

# the names themselves, from what is known of them
def Known(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> Mg.Names:
  match no:
    case St.NamesOk{k0, more, eq, df, so}: Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}

def known_is(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> {Known(c, no) == St.Ctx.N(c) : Mg.Names}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}: Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq)

def Same(+N: Mg.Names, i: U32, j: U32) -> Bool:
  Sd.Name.is_eq(Mg.Names.get(N, i), Mg.Names.get(N, j))

def name_up(-c: St.Ctx, -N: Mg.Names, en: {N == St.Ctx.N(c) : Mg.Names}, -i: U32, -j: U32, e: {Mg.Names.get(N, i) == Mg.Names.get(N, j) : Mg.Name}) -> {Mg.Names.get(St.Ctx.N(c), i) == Mg.Names.get(St.Ctx.N(c), j) : Mg.Name}:
  %en : {Mg.Names.get(_, i) == Mg.Names.get(_, j) : Mg.Name}
  e

def name_no(b: Bool, -c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: Tr(Mg.Names.has(St.Ctx.N(c), i)), hj: Tr(Mg.Names.has(St.Ctx.N(c), j)), ne: Fa(U32.is_eq(i, j)), +e: {Same(Known(c, no), i, j) == b : Bool}) -> Fa(b):
  match b:
    case True{}:
      +N = Known(c, no)
      x = name_up(c, N, known_is(c, no), i, j, Np.name.eq(Mg.Names.get(N, i), Mg.Names.get(N, j), e))
      %ne : Bl(True{}, _)
      %Sl.name_ne(c, no, i, j, hi, hj, x) : Bl(True{}, U32.is_eq(i, _))
      sym_b(U32.is_eq(i, i), True{}, Q.eq.same(i))
    case False{}: {==}

def name_go(b: Bool, -c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: Tr(Mg.Names.has(St.Ctx.N(c), i)), hj: Tr(Mg.Names.has(St.Ctx.N(c), j)), +e: {U32.is_eq(i, j) == b : Bool}) -> Bl(Same(Known(c, no), i, j), b):
  match b:
    case True{}: %Q.eq.of(i, j, e) : Tr(Same(Known(c, no), i, _)); Np.name.refl(Mg.Names.get(Known(c, no), i))
    case False{}: name_no(Same(Known(c, no), i, j), c, no, i, j, hi, hj, e, {==})

# numbers of names are the same as their names are
def name_is(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: Tr(Mg.Names.has(St.Ctx.N(c), i)), hj: Tr(Mg.Names.has(St.Ctx.N(c), j))) -> Bl(Same(St.Ctx.N(c), i, j), U32.is_eq(i, j)):
  %known_is(c, no) : Bl(Same(_, i, j), U32.is_eq(i, j))
  name_go(U32.is_eq(i, j), c, no, i, j, hi, hj, {==})

def and_swap(a: Bool, b: Bool, c: Bool) -> Bl(Bool.and(Bool.and(a, b), c), Bool.and(Bool.and(a, c), b)):
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} b c: {==}

def hits_hit(eq_i: Bool, eq_h: Bool, +p: L.Path, +q: L.Path) -> Bl(L.Hits.hit(eq_i, eq_h, p, q), Bool.and(Bool.and(eq_i, eq_h), L.Path.same(p, q))):
  match eq_i eq_h:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def hits_has.go(hits: L.Hits, hit: Bool, +j: U32, +p: L.Path, +k: U32) -> Bl(L.Hits.has.go(hits, hit, j, p, k), Bool.or(hit, L.Hits.has.go(hits, False{}, j, p, k))):
  match hits hit:
    case L.Hits.nil{} True{}: {==}
    case L.Hits.at{_, _, _, _} True{}: {==}
    case L.Hits.nil{} False{}: {==}
    case L.Hits.at{_, _, _, _} False{}: {==}

def hits_has(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, hits: L.Hits, +j: U32, +p: L.Path, +k: U32, +hk: Tr(Mg.Names.has(St.Ctx.N(c), k)), +ho: HitsOk(St.Ctx.N(c), hits)) -> Bl(L.Hits.has(hits, j, p, k), Lv.Hits.has(hs(St.Ctx.N(c), hits), U32.to_nat(j), pth(p), Mg.Names.get(St.Ctx.N(c), k))):
  match hits:
    case L.Hits.nil{}: {==}
    case L.Hits.at{+i, +q, +h, +rest}:
      +hh = fst(Tr(Mg.Names.has(St.Ctx.N(c), h)), HitsOk(St.Ctx.N(c), rest), ho)
      %Equal.sym(Bool, L.Hits.has.go(rest, L.Hits.hit(U32.is_eq(i, j), U32.is_eq(h, k), p, q), j, p, k), Bool.or(L.Hits.hit(U32.is_eq(i, j), U32.is_eq(h, k), p, q), L.Hits.has(rest, j, p, k)), hits_has.go(rest, L.Hits.hit(U32.is_eq(i, j), U32.is_eq(h, k), p, q), j, p, k)) : Bl(_, Lv.Hits.has(hs(St.Ctx.N(c), L.Hits.at{i, q, h, rest}), U32.to_nat(j), pth(p), Mg.Names.get(St.Ctx.N(c), k)))
      %Equal.sym(Bool, L.Hits.hit(U32.is_eq(i, j), U32.is_eq(h, k), p, q), Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), hits_hit(U32.is_eq(i, j), U32.is_eq(h, k), p, q)) : Bl(Bool.or(_, L.Hits.has(rest, j, p, k)), Lv.Hits.has(hs(St.Ctx.N(c), L.Hits.at{i, q, h, rest}), U32.to_nat(j), pth(p), Mg.Names.get(St.Ctx.N(c), k)))
      %hits_has(c, no, rest, j, p, k, hk, snd(Tr(Mg.Names.has(St.Ctx.N(c), h)), HitsOk(St.Ctx.N(c), rest), ho)) : Bl(Bool.or(Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), L.Hits.has(rest, j, p, k)), Bool.or(Bool.and(Bool.and(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), Lv.Path.is_eq(pth(q), pth(p))), Same(St.Ctx.N(c), h, k)), _))
      %sym_b(Same(St.Ctx.N(c), h, k), U32.is_eq(h, k), name_is(c, no, h, k, hh, hk)) : Bl(Bool.or(Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), L.Hits.has(rest, j, p, k)), Bool.or(Bool.and(Bool.and(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), Lv.Path.is_eq(pth(q), pth(p))), _), L.Hits.has(rest, j, p, k)))
      %path_flip(p, q) : Bl(Bool.or(Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), L.Hits.has(rest, j, p, k)), Bool.or(Bool.and(Bool.and(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), _), U32.is_eq(h, k)), L.Hits.has(rest, j, p, k)))
      %eq_u(i, j) : Bl(Bool.or(Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), L.Hits.has(rest, j, p, k)), Bool.or(Bool.and(Bool.and(_, L.Path.same(p, q)), U32.is_eq(h, k)), L.Hits.has(rest, j, p, k)))
      Equal.cong(Bool, Bool, x => Bool.or(x, L.Hits.has(rest, j, p, k)), Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), L.Path.same(p, q)), Bool.and(Bool.and(U32.is_eq(i, j), L.Path.same(p, q)), U32.is_eq(h, k)), and_swap(U32.is_eq(i, j), U32.is_eq(h, k), L.Path.same(p, q)))
