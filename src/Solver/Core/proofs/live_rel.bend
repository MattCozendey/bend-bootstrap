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
import ../../../Shared/proofs/split.bend as By
import ./live_theory.bend as Li
import ../../../Shared/proofs/nat.bend as Znat
import ../../../Shared/proofs/arith.bend as A
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# The guards of the core as guards of the kernel
# ==============================================



def Bl(-a: Bool, -b: Bool) -> Data:
  {a == b : Bool}
# Numbers
# -------
# Paths and patterns
# ------------------

def Steps() -> Data:
  List<&2, Bool>

def pth(p: L.Path) -> Steps:
  match p:
    case L.Path.nil{}:
      Nil{}
    case L.Path.in{b, up}:
      Con{b, pth(up)}

def pt(p: L.Pat) -> Lv.Pat:
  match p:
    case L.Pat.hole{}:
      Lv.Pat.hole{}
    case L.Pat.pair{a, b}:
      Lv.Pat.pair{pt(a), pt(b)}

def path_same(p: L.Path, q: L.Path) -> Bl(L.Path.same(p, q), Lv.Path.is_eq(pth(p), pth(q))):
  match p q:
    case _ L.Path.nil{}:
      {==}
    case L.Path.nil{} L.Path.in{_, _}:
      {==}
    case L.Path.in{True{}, a} L.Path.in{True{}, b}:
      path_same(a, b)
    case L.Path.in{False{}, a} L.Path.in{False{}, b}:
      path_same(a, b)
    case L.Path.in{True{}, _} L.Path.in{False{}, _}:
      {==}
    case L.Path.in{False{}, _} L.Path.in{True{}, _}:
      {==}

def path_flip(p: L.Path, q: L.Path) -> Bl(L.Path.same(p, q), Lv.Path.is_eq(pth(q), pth(p))):
  match p q:
    case _ L.Path.nil{}:
      {==}
    case L.Path.nil{} L.Path.in{_, _}:
      {==}
    case L.Path.in{True{}, a} L.Path.in{True{}, b}:
      path_flip(a, b)
    case L.Path.in{False{}, a} L.Path.in{False{}, b}:
      path_flip(a, b)
    case L.Path.in{True{}, _} L.Path.in{False{}, _}:
      {==}
    case L.Path.in{False{}, _} L.Path.in{True{}, _}:
      {==}

def path_turn(p: L.Path, +acc: L.Path) -> {pth(L.Path.turn(p, acc)) == Lv.Path.reverse(pth(p), pth(acc)) : Steps}:
  match p:
    case L.Path.nil{}:
      {==}
    case L.Path.in{+b, up}:
      path_turn(up, L.Path.in{b, acc})

def split_ins(path: L.Path, p: L.Pat) -> {pt(L.Pat.split(path, p)) == Lv.Pat.ins(pth(path), pt(p)) : Lv.Pat}:
  match path p:
    case L.Path.nil{} p:
      {==}
    case L.Path.in{True{}, +rest} L.Pat.pair{+a, +b}:
      %split_ins(rest, b) : {Lv.Pat.pair{pt(a), pt(L.Pat.split(rest, b))} == Lv.Pat.pair{pt(a), _} : Lv.Pat}
      {==}
    case L.Path.in{True{}, +rest} L.Pat.hole{}:
      %split_ins(rest, p) : {Lv.Pat.pair{Lv.Pat.hole{}, pt(L.Pat.split(rest, p))} == Lv.Pat.pair{Lv.Pat.hole{}, _} : Lv.Pat}
      {==}
    case L.Path.in{False{}, +rest} L.Pat.pair{+a, +b}:
      %split_ins(rest, a) : {Lv.Pat.pair{pt(L.Pat.split(rest, a)), pt(b)} == Lv.Pat.pair{_, pt(b)} : Lv.Pat}
      {==}
    case L.Path.in{False{}, +rest} L.Pat.hole{}:
      %split_ins(rest, p) : {Lv.Pat.pair{pt(L.Pat.split(rest, p)), Lv.Pat.hole{}} == Lv.Pat.pair{_, Lv.Pat.hole{}} : Lv.Pat}
      {==}

def if_ins(b: Bool, +path: L.Path, +p: L.Pat) -> {pt(L.Pat.if(b, path, p)) == Lv.Pat.ins.if(b, pth(path), pt(p)) : Lv.Pat}:
  match b:
    case True{}:
      %path_turn(path, L.Path.nil{}) : {pt(L.Pat.split(L.Path.turn(path, L.Path.nil{}), p)) == Lv.Pat.ins(_, pt(p)) : Lv.Pat}
      split_ins(L.Path.turn(path, L.Path.nil{}), p)
    case False{}:
      {==}

# Tags
# ----

def Pieces() -> Data:
  List<&2, Maybe<&2, Lv.Piece>>

def tg(t: L.Tag) -> Maybe<&2, Lv.Piece>:
  match t:
    case L.Tag.none{}:
      None{}
    case L.Tag.at{j, p}:
      Some{Lv.Piece{U32.to_nat(j), pth(p)}}

def tgs(ts: List<&2, L.Tag>) -> Pieces:
  match ts:
    case Nil{}:
      ts
    case Con{t, rest}:
      Con{tg(t), tgs(rest)}

# k variables that are not of the case tree, before the others
def Nones(k: Nat, ts: Pieces) -> Pieces:
  match k:
    case 0n:
      ts
    case 1n+p:
      Con{None{}, Nones(p, ts)}

def hs(+N: Mg.Names, h: L.Hits) -> List<&2, Lv.Hit>:
  match h:
    case L.Hits.nil{}:
      Nil{}
    case L.Hits.at{j, p, k, rest}:
      Con{Lv.Hit{U32.to_nat(j), pth(p), Mg.Names.get(N, k)}, hs(N, rest)}

# each label that was hit is the number of a name
def HitsOk(-N: Mg.Names, h: L.Hits) -> Data:
  match h:
    case L.Hits.nil{}:
      Unit
    case L.Hits.at{_, _, k, rest}:
      Ar.Both<K.Yes(Mg.Names.has(N, k)), HitsOk(N, rest)>

# g under k binders more
def gd(N: Mg.Names, ds: List<&2, Bk.Def>, i: Nat, g: L.Guard, k: Nat) -> Lv.Guard:
  match g:
    case L.Guard{_, tags, cols, _, hits}:
      Lv.Guard{ds, i, L.Bools.turn(cols, Nil{}), Nones(k, tgs(tags)), hs(N, hits)}

def gd.N(+c: St.Ctx, i: Nat, g: L.Guard, kk: Nat) -> Lv.Guard:
  gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)


def gd_bind(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -k: Nat) -> {Lv.Guard.bind(gd(N, ds, i, g, k), None{}) == gd(N, ds, i, g, 1n+k) : Lv.Guard}:
  match g:
    case L.Guard{_, _, _, _, _}:
      {==}

def gd_tag(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -p: L.Tag) -> {Lv.Guard.bind(gd(N, ds, i, g, 0n), tg(p)) == gd(N, ds, i, L.Guard.bind(g, p), 0n) : Lv.Guard}:
  match g:
    case L.Guard{_, _, _, _, _}:
      {==}

# Patterns of columns
# -------------------

def pat_nones(k: Nat, -ts: Pieces, +j: Nat, -p: Lv.Pat) -> {Lv.Pat.of_tags(Nones(k, ts), j, p) == Lv.Pat.of_tags(ts, j, p) : Lv.Pat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      pat_nones(q, ts, j, p)

def pat_tags(ts: List<&2, L.Tag>, +j: U32, +p: L.Pat) -> {pt(L.Pat.tags(ts, j, p)) == Lv.Pat.of_tags(tgs(ts), U32.to_nat(j), pt(p)) : Lv.Pat}:
  match ts:
    case Nil{}:
      {==}
    case Con{L.Tag.none{}, rest}:
      pat_tags(rest, j, p)
    case Con{L.Tag.at{+i, +path}, +rest}:
      +t1 = L.Pat.if(U32.is_eq(i, j), path, p)
      %Znat.eq.to(i, j) : {pt(L.Pat.tags(rest, j, t1)) == Lv.Pat.of_tags(tgs(rest), U32.to_nat(j), Lv.Pat.ins.if(_, pth(path), pt(p))) : Lv.Pat}
      %if_ins(U32.is_eq(i, j), path, p) : {pt(L.Pat.tags(rest, j, t1)) == Lv.Pat.of_tags(tgs(rest), U32.to_nat(j), _) : Lv.Pat}
      pat_tags(rest, j, t1)

def pat_hits(-N: Mg.Names, h: L.Hits, +j: U32, +p: L.Pat) -> {pt(L.Pat.hits(h, j, p)) == Lv.Pat.of_hits(hs(N, h), U32.to_nat(j), pt(p)) : Lv.Pat}:
  match h:
    case L.Hits.nil{}:
      {==}
    case L.Hits.at{+i, +path, _, +rest}:
      +t1 = L.Pat.if(U32.is_eq(i, j), path, p)
      %Znat.eq.to(i, j) : {pt(L.Pat.hits(rest, j, t1)) == Lv.Pat.of_hits(hs(N, rest), U32.to_nat(j), Lv.Pat.ins.if(_, pth(path), pt(p))) : Lv.Pat}
      %if_ins(U32.is_eq(i, j), path, p) : {pt(L.Pat.hits(rest, j, t1)) == Lv.Pat.of_hits(hs(N, rest), U32.to_nat(j), _) : Lv.Pat}
      pat_hits(N, rest, j, t1)

def gd_pat(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, +k: Nat, +j: U32) -> {pt(L.Guard.pat(g, j)) == Lv.Guard.pat(gd(N, ds, i, g, k), U32.to_nat(j)) : Lv.Pat}:
  match g:
    case L.Guard{_, +tags, _, _, +hits}:
      +t1 = L.Pat.tags(tags, j, L.Pat.hole{})
      %Equal.sym(Lv.Pat, Lv.Pat.of_tags(Nones(k, tgs(tags)), U32.to_nat(j), Lv.Pat.hole{}), Lv.Pat.of_tags(tgs(tags), U32.to_nat(j), Lv.Pat.hole{}), pat_nones(k, tgs(tags), U32.to_nat(j), Lv.Pat.hole{})) : {pt(L.Pat.hits(hits, j, t1)) == Lv.Pat.of_hits(hs(N, hits), U32.to_nat(j), _) : Lv.Pat}
      %pat_tags(tags, j, L.Pat.hole{}) : {pt(L.Pat.hits(hits, j, t1)) == Lv.Pat.of_hits(hs(N, hits), U32.to_nat(j), _) : Lv.Pat}
      pat_hits(N, hits, j, t1)

# Pieces
# ------

# the index i is one of the k that are not of the case tree, or one of ts
def Past(b: Bool, ts: Pieces, i: Nat) -> Maybe<&2, Lv.Piece>:
  match b:
    case True{}:
      None{}
    case False{}:
      Lv.Tags.at(ts, i)

def at_nones(k: Nat, +ts: Pieces, i: Nat) -> {Lv.Tags.at(Nones(k, ts), i) == Past(Nat.is_lt(i, k), ts, Nat.sub(i, k)) : Maybe<&2, Lv.Piece>}:
  match k i:
    case _ 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+p 1n+j:
      at_nones(p, ts, j)

def tags_get(ts: List<&2, L.Tag>, i: Nat) -> {tg(L.Tags.get(ts, i)) == Lv.Tags.at(tgs(ts), i) : Maybe<&2, Lv.Piece>}:
  match ts i:
    case Nil{} i:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      tags_get(rest, p)

def Gdepth(g: L.Guard) -> U32:
  match g:
    case L.Guard{depth, _, _, _, _}:
      depth

def Ghits(g: L.Guard) -> L.Hits:
  match g:
    case L.Guard{_, _, _, _, hits}:
      hits

# l is k binders under g
def Under(-g: L.Guard, -k: Nat, -l: U32) -> Data:
  {U32.to_nat(l) == Nat.add(U32.to_nat(Gdepth(g)), k) : Nat}

def tag_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -d: Nat, g: L.Guard, +k: Nat, +l: U32, +i: U32, h: Under(g, k, l)) -> {tg(L.Guard.tag(g, l, i)) == Lv.Tags.at(Lv.Guard.tags(gd(N, ds, d, g, k)), U32.to_nat(i)) : Maybe<&2, Lv.Piece>}:
  match g:
    case L.Guard{+depth, +tags, _, _, _}:
      -t1 = Past(Nat.is_lt(U32.to_nat(i), k), tgs(tags), Nat.sub(U32.to_nat(i), k))
      +h = h
      +fk = N.fits.part(U32.to_nat(depth), 32n, k, (%h : K.Yes(N.fits(32n, _)); Dou.fits.u32(l)))
      %Equal.sym(Maybe<&2, Lv.Piece>, Lv.Tags.at(Nones(k, tgs(tags)), U32.to_nat(i)), t1, at_nones(k, tgs(tags), U32.to_nat(i))) : {tg(L.Tag.if(U32.is_lt(i, U32.sub(l, depth)), tags, U32.sub(i, U32.sub(l, depth)))) == _ : Maybe<&2, Lv.Piece>}
      %Equal.sym(U32, U32.sub(l, depth), U.U(k), (+d2 = U32.to_nat(depth); %U321.back(l) : {U32.sub(_, depth) == U.U(k) : U32}; %U321.back(depth) : {U32.sub(U.U(U32.to_nat(l)), _) == U.U(k) : U32}; %Equal.sym(Nat, U32.to_nat(l), Nat.add(d2, k), h) : {U32.sub(U.U(_), U.U(U32.to_nat(depth))) == U.U(k) : U32}; (%K.sub.add(d2, k) : {U32.sub(U.U(Nat.add(d2, k)), U.U(d2)) == U.U(_) : U32}; U.sub(Nat.add(d2, k), d2, K.le.add(d2, k))))) : {tg(L.Tag.if(U32.is_lt(i, _), tags, U32.sub(i, _))) == t1 : Maybe<&2, Lv.Piece>}
      %Equal.sym(Bool, U32.is_lt(i, U.U(k)), Nat.is_lt(U32.to_nat(i), k),
        (%U321.to.from(k, fk) : Bl(U32.is_lt(i, U.U(k)), Nat.is_lt(U32.to_nat(i), _)); Znat.lt.to(i, U.U(k)))
        ) : {tg(L.Tag.if(_, tags, U32.sub(i, U.U(k)))) == t1 : Maybe<&2, Lv.Piece>}
      By.bool.of(Nat.is_lt(U32.to_nat(i), k), b => {tg(L.Tag.if(b, tags, U32.sub(i, U.U(k)))) == Past(b, tgs(tags), Nat.sub(U32.to_nat(i), k)) : Maybe<&2, Lv.Piece>}, +e => {==}, e => (+n = U32.to_nat(i); -t2 = Lv.Tags.at(tgs(tags), Nat.sub(n, k)); %U321.back(i) : {tg(L.Tags.get(tags, U32.to_nat(U32.sub(_, U.U(k))))) == t2 : Maybe<&2, Lv.Piece>}; %Equal.sym(U32, U32.sub(U.U(n), U.U(k)), U.U(Nat.sub(n, k)), U.sub(n, k, K.lt.not(n, k, e))) : {tg(L.Tags.get(tags, U32.to_nat(_))) == t2 : Maybe<&2, Lv.Piece>}; %Equal.sym(Nat, U32.to_nat(U.U(Nat.sub(n, k))), Nat.sub(n, k), U321.to.from(Nat.sub(n, k), N.fits.le(32n, Nat.sub(n, k), n, A.sub.le(n, k), Dou.fits.u32(i)))) : {tg(L.Tags.get(tags, _)) == t2 : Maybe<&2, Lv.Piece>}; tags_get(tags, Nat.sub(n, k))))

def tag_is(t: L.Tag, +j: U32, +p: L.Path) -> Bl(L.Tag.is(t, j, p), Lv.Piece.is(tg(t), U32.to_nat(j), pth(p))):
  match t:
    case L.Tag.none{}:
      {==}
    case L.Tag.at{+i, +q}:
      -t1 = Bool.and(U32.is_eq(i, j), L.Path.same(p, q))
      %Znat.eq.to(i, j) : Bl(t1, Bool.and(_, Lv.Path.is_eq(pth(q), pth(p))))
      %path_flip(p, q) : Bl(t1, Bool.and(U32.is_eq(i, j), _))
      {==}

# the names themselves, from what is known of them
def Known(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> Mg.Names:
  match no:
    case St.NamesOk{k0, more, _, _, _}:
      Con{k0, Kt.append.of2(more)}

def known_is(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> {Known(c, no) == St.Ctx.N(c) : Mg.Names}:
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, Kt.append.of2(more)}, eq)

def Same(+N: Mg.Names, i: U32, j: U32) -> Bool:
  Sd.Name.is_eq(Mg.Names.get(N, i), Mg.Names.get(N, j))

def hits_has(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, hits: L.Hits, +j: U32, +p: L.Path, +k: U32, +hk: St.Yes.has(c, k), +ho: HitsOk(St.Ctx.N(c), hits)) -> Bl(L.Hits.has(hits, j, p, k), Lv.Hits.has(hs(St.Ctx.N(c), hits), U32.to_nat(j), pth(p), Mg.Names.get(St.Ctx.N(c), k))):
  match hits:
    case L.Hits.nil{}:
      {==}
    case L.Hits.at{+i, +q, +h, +rest}:
      +t4 = L.Path.same(p, q)
      -t3 = L.Hits.has(rest, j, p, k)
      -t2 = L.Hits.has(hits, j, p, k)
      -t1 = Bool.and(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), Lv.Path.is_eq(pth(q), pth(p)))
      +hh = Li.fst(St.Yes.has(c, h), HitsOk(St.Ctx.N(c), rest), ho)
      %hits_has(c, no, rest, j, p, k, hk, Li.snd(St.Yes.has(c, h), HitsOk(St.Ctx.N(c), rest), ho)) : Bl(t2, Bool.or(Bool.and(t1, Same(St.Ctx.N(c), h, k)), _))
      %Equal.sym(Bool, Same(St.Ctx.N(c), h, k), U32.is_eq(h, k), (%known_is(c, no) : Bl(Same(_, h, k), U32.is_eq(h, k)); By.bool.of(U32.is_eq(h, k), b => Bl(Same(Known(c, no), h, k), b), +e => (%Q.eq.of(h, k, e) : K.Yes(Same(Known(c, no), h, _)); Np.name.refl(Mg.Names.get(Known(c, no), h))), e => By.bool.of(Same(Known(c, no), h, k), b2 => K.No(b2), +e2 => (+N = Known(c, no); x2 = {(%known_is(c, no) : {Mg.Names.get(_, h) == Mg.Names.get(_, k) : Mg.Name}; Np.name.eq(Mg.Names.get(N, h), Mg.Names.get(N, k), e2)) : {Mg.Names.get(St.Ctx.N(c), h) == Mg.Names.get(St.Ctx.N(c), k) : Mg.Name}}; %e : Bl(True{}, _); %Sl.name_ne(c, no, h, k, hh, hk, x2) : Bl(True{}, U32.is_eq(h, _)); Equal.sym(Bool, U32.is_eq(h, h), True{}, Q.eq.same(h))), e2 => {==})))) : Bl(t2, Bool.or(Bool.and(t1, _), t3))
      %path_flip(p, q) : Bl(t2, Bool.or(Bool.and(Bool.and(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), _), U32.is_eq(h, k)), t3))
      %Znat.eq.to(i, j) : Bl(t2, Bool.or(Bool.and(Bool.and(_, t4), U32.is_eq(h, k)), t3))
      Equal.cong(Bool, Bool, x => Bool.or(x, t3), Bool.and(Te.and.of2(i, j, h, k), t4), Bool.and(Bool.and(U32.is_eq(i, j), t4), U32.is_eq(h, k)), {\{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: b3 => c2 => {==}; \{}}} : @a2: Bool -> @b4: Bool -> @c3: Bool -> Bl(Bool.and(Bool.and(a2, b4), c3), Bool.and(Bool.and(a2, c3), b4))}(U32.is_eq(i, j), U32.is_eq(h, k), t4))
def Tr(-b: Bool) -> Data:
  {b == True{} : Bool}
