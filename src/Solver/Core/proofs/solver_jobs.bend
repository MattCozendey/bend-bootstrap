import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../ones.bend as O
import ./part_proof.bend as Pp
import ./part_known.bend as Pk
import ./ones_known.bend as Ok
import ./solver_check.bend as Ck
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# A new job is right
# ==================
#
# What it does not ask for was accepted before. So the solver can keep it, wait with it and run it later.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>


def within_more(m: Names(), +k: Name(), +rest: Names(), +h: K.Yes(Th.Names.within(m, rest))) -> K.Yes(Th.Names.within(m, Con{k, rest})):
  match m:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Con{k, rest}, j), Th.Names.within(more, Con{k, rest}),
        (%Equal.sym(Bool, Th.Names.has(rest, j), True{}, K.and.l(Th.Names.has(rest, j), Th.Names.within(more, rest), h)) : K.Yes(Bool.or(Sd.Name.is_eq(k, j), _)); K.or.t(Sd.Name.is_eq(k, j))),
        within_more(more, k, rest, K.and.r(Th.Names.has(rest, j), Th.Names.within(more, rest), h)))

def has_first(+k: Name(), -rest: Names()) -> K.Yes(Th.Names.has(Con{k, rest}, k)):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : K.Yes(Bool.or(_, Th.Names.has(rest, k)))
  {==}

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# What is known already
# ---------------------

def left_if(b: Bool, +k: Name(), +m: Names(), +rest: Names(), +ih: Is(Th.Names.within(m, rest)), go: Is(Th.Names.within(m, rest)) -> Is(Th.Names.within(m, Con{k, rest})), hk: Is(Th.Names.has(Con{k, rest}, k))) -> Is(Th.Names.within(V.Names.known.if(b, k, m), Con{k, rest})):
  match b:
    case True{}:
      K.and.i(Th.Names.has(Con{k, rest}, k), Th.Names.within(m, Con{k, rest}), hk, go(ih))
    case False{}:
      go(ih)

def known_within(ks: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>) -> Is(Th.Names.within(V.Names.known(ks, ps, ones), ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      left_if(Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k)), k, V.Names.known(rest, ps, ones), rest, known_within(rest, ps, ones), h => within_more(V.Names.known(rest, ps, ones), k, rest, h), has_first(k, rest))

def Got(+ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +k: Name()) -> Bool:
  Te.or.has(ps, k, ones)

def eq_if(b: Bool, +j: Name(), +k: Name(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -r: Bool, e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: Is(Got(ps, ones, j)), h: Is(Bool.or(b, r)), go: Is(r) -> Is(Got(ps, ones, k))) -> Is(Got(ps, ones, k)):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Is(Got(ps, ones, _))
      hj
    case False{}:
      go(h)

def got_if(b: Bool, +j: Name(), +k: Name(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +m: Names(), e: {Got(ps, ones, j) == b : Bool}, h: Is(Th.Names.has(V.Names.known.if(b, j, m), k)), go: Is(Th.Names.has(m, k)) -> Is(Got(ps, ones, k))) -> Is(Got(ps, ones, k)):
  match b:
    case True{}:
      eq_if(Sd.Name.is_eq(j, k), j, k, ps, ones, Th.Names.has(m, k), {==}, e, h, go)
    case False{}:
      go(h)

# a name that is not asked for has a part or a 1 of its own
def known_got(ks: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +k: Name(), h: Is(Th.Names.has(V.Names.known(ks, ps, ones), k))) -> Is(Got(ps, ones, k)):
  match ks:
    case Nil{}:
      K.ff(Is(Got(ps, ones, k)), h)
    case Con{+j, +rest}:
      got_if(Got(ps, ones, j), j, k, ps, ones, V.Names.known(rest, ps, ones), {==}, h, x => known_got(rest, ps, ones, k, x))

# the def at n places after the index i, when the one there has a name of ks
def from_known(-ds: Defs(), rest: Defs(), n: Nat, +ks: Names(), +i: Nat, -j: Nat, +d: Bk.Def, ej: {Nat.add(n, i) == j : Nat}, at: {List.get(&2, Bk.Def, rest, n) == Some{d} : Maybe<&2, Bk.Def>}, hk: K.Yes(Th.Names.has(ks, L.Def.name(d))), xs: Sp.KnownsIn(ds, ks, i, rest)) -> Sp.Known<ds, j>:
  match rest n xs:
    case Nil{} n _:
      K.ff(Sp.Known<ds, j>, (%at : {Maybe.is_some(&2, Bk.Def, None{}) == Maybe.is_some(&2, Bk.Def, _) : Bool}; {==}))
    case Con{Bk.Def{+k, +T, +v, +o}, _} 0n Sp.And{x, _}:
      %ej : Sp.Known<ds, _>
      By.bool(Th.Names.has(ks, k), b => @e: K.Yes(b) -> @x2: Sp.Known.if(b, ds, i) -> Sp.Known<ds, i>, e => x2 => x2, e => x2 => K.ff(Sp.Known<ds, i>, e))(Equal.trans(Bool, Th.Names.has(ks, k), Th.Names.has(ks, L.Def.name(d)), True{}, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Th.Names.has(ks, By.maybe(Bk.Def, m, m2 => Name(), k, d2 => L.Def.name(d2))), Some{Bk.Def{k, T, v, o}}, Some{d}, at), hk))(x)
    case Con{Bk.Def{_, T, _, _}, more} 1n+(+m) Sp.And{_, xs}:
      from_known(ds, more, m, ks, 1n+i, j, d, (%ej : {Nat.add(m, 1n+i) == _ : Nat}; K.add.succ(m, i)), at, hk, xs)

def parts_known(ps: List<&2, V.Part>, +ds: Defs(), +i: Nat, +d: Bk.Def, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: K.Yes(V.Parts.has(ps, L.Def.name(d))), ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p))) -> Sp.Known<ds, i>:
  match ps ok:
    case Nil{} _:
      K.ff(Sp.Known<ds, i>, h)
    case Con{+p, +rest} Sp.And{x, xs}:
      By.bool.of(V.Part.has(p, L.Def.name(d)), b => @h2: K.Yes(Bool.or(b, V.Parts.has(rest, L.Def.name(d)))) -> Sp.Known<ds, i>, e => h2 => {\{V.Part: +ks => _ => h3 => \{Sp.And: em => x2 => from_known(ds, ds, i, ks, 0n, i, d, K.add.zero(i), at, (%Ck.marks(ks, L.Def.name(d)) : {_ == True{} : Bool}; (%em : K.Yes(Y.Marks.has(L.Def.name(d), _)); h3)), Pk.knowns(ds, ks, x2)); \{}}; \{}} : @p2: V.Part -> @h3: K.Yes(V.Part.has(p2, L.Def.name(d))) -> @ok2: Sp.Part.In(ds, p2) -> Sp.Known<ds, i>}(p, e, x), e => h2 => parts_known(rest, ds, i, d, at, h2, xs))(h)

def names_known(+ds: Defs(), rest: Defs(), +i: Nat, +js: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +e: {Pa.drop(ds, i) == rest : Defs()}, +ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p)), +os: Sp.Ones.Ok(ds, ones)) -> Sp.KnownsIn(ds, V.Names.known(js, ps, ones), i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +t1: Bk.Def = Bk.Def{k, T, v, o}
      +t2 = L.Def.name(t1)
      Sp.And{
        By.bool(Th.Names.has(V.Names.known(js, ps, ones), k), b2 => @go: (K.Yes(b2) -> Sp.Known<ds, i>) -> Sp.Known.if(b2, ds, i), go => go({==}), go => Unit{})(h => By.bool(V.Parts.has(ps, k), b => @e2: {V.Parts.has(ps, t2) == b : Bool} -> @h2: K.Yes(Bool.or(b, O.Ones.has(ones, t2))) -> Sp.Known<ds, i>, e2 => h2 => parts_known(ps, ds, i, t1, Pp.drop_get(ds, i, t1, more, e), e2, ok), e2 => h2 => Ok.one_known(Nm.Trie.get(O.One, t2, ones), ds, i, t2, t1, {==}, Pp.drop_get(ds, i, t1, more, e), h2, Ok.get_ok(ones, ds, t2, os)))({==})(known_got(js, ps, ones, k, h))),
        names_known(ds, more, 1n+i, js, ps, ones, Pa.drop_next(ds, i, t1, more, e), ok, os)}

def none_known(-ds: Defs(), rest: Defs(), -i: Nat) -> Sp.KnownsIn(ds, Nil{}, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, more}:
      Sp.And{Unit{}, none_known(ds, more, 1n+i)}

# A new job
# ---------

def OldOk(+ds: Defs(), +p: V.Part, +step: Nat, +old: V.Part) -> Data:
  Sp.And<Sp.And<Sp.Part.Marked(old), K.Yes(Bool.or(Nat.is_eq(step, 0n), V.Part.is_empty(old)))>, Sp.And<K.Yes(Th.Names.within(Sp.Part.ks(old), Sp.Part.ks(p))), Sp.KnownsIn(ds, Sp.Part.ks(old), 0n, ds)>>

def old_ok(step: Nat, p: V.Part, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +ds: Defs(), ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p)), os: Sp.Ones.Ok(ds, ones)) -> OldOk(ds, p, step, V.Part.known(step, ps, ones, p)):
  match step p:
    case 0n V.Part{+ks, _}:
      Sp.And{Sp.And{{==}, {==}}, Sp.And{known_within(ks, ps, ones), names_known(ds, ds, 0n, ks, ps, ones, Pa.drop_zero(ds), ok, os)}}
    case 1n+_ V.Part{_, _}:
      Sp.And{Sp.And{{==}, {==}}, Sp.And{{==}, none_known(ds, ds, 0n)}}

type Known<-i: D.Instance, -world: World(), -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>> is Data:
  Known{ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p)), os: Sp.Ones.Ok(D.Instance.fill(i, world), ones)}

def job_of(+asked: Names(), +step: Nat, +i: D.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>) -> Sp.Job.Ok(i, world, x, V.Job.of(asked, step, i, x, parts, ones)):
  match h:
    case Known{ps, os}:
      Sp.And{{==}, old_ok(step, V.Names.part(asked, x), parts, ones, D.Instance.fill(i, world), ps, os)}

def job_fit(j: V.Job, +first: Names(), +step: Nat, +i: D.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.fit(j, first, step, i, x, parts, ones)):
  match j:
    case V.Job{_, _, _, _, _, True{}}:
      hj
    case V.Job{_, _, _, _, _, False{}}:
      job_of(first, step, i, world, x, parts, ones, h)

def job_plain(plain: Names(), j: V.Job, +first: Names(), +step: Nat, +i: D.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.plain(plain, j, first, step, i, x, parts, ones)):
  match plain:
    case Con{+k, +ks}:
      job_fit(V.Job.of(plain, step, i, x, parts, ones), first, step, i, world, x, parts, ones, h, job_of(plain, step, i, world, x, parts, ones, h))
    case Nil{}:
      job_fit(j, first, step, i, world, x, parts, ones, h, hj)

def job_pick(j: V.Job, plain: Unit -> Names(), +first: Names(), +step: Nat, +i: D.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.pick(j, plain, first, step, i, x, parts, ones)):
  match j:
    case V.Job{_, _, _, _, Nil{}, True{}}:
      hj
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      job_plain(plain(Unit{}), j, first, step, i, world, x, parts, ones, h, hj)
    case V.Job{+asked, +p, +old, +b, Con{+c, +cs}, +fit}:
      job_plain(plain(Unit{}), j, first, step, i, world, x, parts, ones, h, hj)

# The runs that wait
# ------------------

def Runs.Ok(+i: D.Instance, +world: World(), +x: Sh.Shelf, runs: List<&2, V.Run>) -> Data:
  Sp.Every(V.Run, runs, r => Sp.Run.Ok(i, world, x, r))

def Taken.Ok(+i: D.Instance, +world: World(), +x: Sh.Shelf, t: V.Taken) -> Data:
  match t:
    case V.Taken{r, runs}:
      Sp.And<Sp.Run.Ok(i, world, x, r), Runs.Ok(i, world, x, runs)>

def take(runs: List<&2, V.Run>, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, -i: D.Instance, -world: World(), -x: Sh.Shelf, h: Runs.Ok(i, world, x, runs), n: Sp.Run.Ok(i, world, x, new)) -> Taken.Ok(i, world, x, V.Runs.take(runs, step, ks, c, open, new)):
  match runs h:
    case Nil{} _:
      Sp.And{n, Unit{}}
    case Con{+r, +rest} Sp.And{pr, +ps}:
      {\{True: t2 => _ => Sp.And{pr, ps}; \{False: \{V.Taken: _ => _ => \{Sp.And: a => b => Sp.And{a, Sp.And{pr, b}}; \{}}; \{}}; \{}}} : @less2: Bool -> @t3: V.Taken -> @h2: Taken.Ok(i, world, x, t3) -> Taken.Ok(i, world, x, V.Taken.if(less2, r, rest, t3))}(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))), V.Runs.take(rest, step, ks, c, open, new), take(rest, step, ks, c, open, new, i, world, x, ps, n))

def best(+runs: List<&2, V.Run>, +step: Nat, j: V.Job, +open: Names(), +i: D.Instance, +world: World(), +x: Sh.Shelf, h: Runs.Ok(i, world, x, runs), n: Sp.Job.Ok(i, world, x, j)) -> Taken.Ok(i, world, x, V.Runs.best(runs, step, j, open)):
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      take(runs, step, asked, p, open, V.Run.of(j), i, world, x, h, {\{V.Job: _ => p2 => old2 => step2 => _ => _ => h2 => Sp.And{h2, Dou.fits.u32(U32.add(V.Step.units(step2), V.Part.units(p2, old2)))}; \{}} : @+j2: V.Job -> @h2: Sp.Job.Ok(i, world, x, j2) -> Sp.Run.Ok(i, world, x, V.Run.of(j2))}(j, n))
