import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/access.bend as A
import ../../impl.bend as S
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

def within_more(m: Names(), +k: Name(), +rest: Names(), +h: Is(Th.Names.within(m, rest))) -> Is(Th.Names.within(m, Con{k, rest})):
  match m:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Con{k, rest}, j), Th.Names.within(more, Con{k, rest}),
        (%Equal.sym(Bool, Th.Names.has(rest, j), True{}, K.and.l(Th.Names.has(rest, j), Th.Names.within(more, rest), h)) : Is(Bool.or(Sd.Name.is_eq(k, j), _)); K.or.t(Sd.Name.is_eq(k, j))),
        within_more(more, k, rest, K.and.r(Th.Names.has(rest, j), Th.Names.within(more, rest), h)))

def has_first(+k: Name(), -rest: Names()) -> Is(Th.Names.has(Con{k, rest}, k)):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : Is(Bool.or(_, Th.Names.has(rest, k)))
  {==}

def known_within(ks: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>) -> Is(Th.Names.within(V.Names.known(ks, ps, ones), ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      left_if(Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k)), k, V.Names.known(rest, ps, ones), rest, known_within(rest, ps, ones), h => within_more(V.Names.known(rest, ps, ones), k, rest, h), has_first(k, rest))

def Got(+ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +k: Name()) -> Bool:
  Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))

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

def one_known(b: Bool, -ds: Defs(), -i: Nat, e: Is(b), x: Sp.Known.if(b, ds, i)) -> Sp.Known<ds, i>:
  match b:
    case True{}:
      x
    case False{}:
      K.ff(Sp.Known<ds, i>, e)

def Some.name(m: Maybe<&2, Bk.Def>, k: Name()) -> Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      k

# the def at n places after the index i, when the one there has a name of ks
def from_known(-ds: Defs(), rest: Defs(), n: Nat, +ks: Names(), +i: Nat, -j: Nat, +d: Bk.Def, ej: {Nat.add(n, i) == j : Nat}, at: {List.get(&2, Bk.Def, rest, n) == Some{d} : Maybe<&2, Bk.Def>}, hk: Is(Th.Names.has(ks, L.Def.name(d))), xs: Sp.KnownsIn(ds, ks, i, rest)) -> Sp.Known<ds, j>:
  match rest n xs:
    case Nil{} n _:
      K.ff(Sp.Known<ds, j>, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Maybe.is_some(&2, Bk.Def, m), None{}, Some{d}, at))
    case Con{Bk.Def{+k, +T, +v, +o}, more} 0n Sp.And{x, _}:
      %ej : Sp.Known<ds, _>
      one_known(Th.Names.has(ks, k), ds, i, Equal.trans(Bool, Th.Names.has(ks, k), Th.Names.has(ks, L.Def.name(d)), True{}, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Th.Names.has(ks, Some.name(m, k)), Some{Bk.Def{k, T, v, o}}, Some{d}, at), hk), x)
    case Con{Bk.Def{k, T, v, o}, more} 1n+(+m) Sp.And{_, xs}:
      from_known(ds, more, m, ks, 1n+i, j, d, Equal.trans(Nat, Nat.add(m, 1n+i), 1n+Nat.add(m, i), j, K.add.succ(m, i), ej), at, hk, xs)

def at_known(+ds: Defs(), +ks: Names(), +i: Nat, +d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, hk: Is(Th.Names.has(ks, L.Def.name(d))), xs: Sp.KnownsIn(ds, ks, 0n, ds)) -> Sp.Known<ds, i>:
  from_known(ds, ds, i, ks, 0n, i, d, K.add.zero(i), at, hk, xs)

def part_known(p: V.Part, +ds: Defs(), +i: Nat, +d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Is(V.Part.has(p, L.Def.name(d))), ok: Sp.Part.In(ds, p)) -> Sp.Known<ds, i>:
  match p ok:
    case V.Part{+ks, s} Sp.And{em, x}:
      at_known(ds, ks, i, d, at,
        Equal.trans(Bool, Th.Names.has(ks, L.Def.name(d)), Y.Marks.has(L.Def.name(d), V.Marks.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(L.Def.name(d), V.Marks.of(ks)), Th.Names.has(ks, L.Def.name(d)), Ck.marks(ks, L.Def.name(d))),
          (%em : Is(Y.Marks.has(L.Def.name(d), _)); h)),
        Pk.knowns(ds, ks, x))

def part_if(b: Bool, +p: V.Part, +rest: Bool, +ds: Defs(), +i: Nat, +d: Bk.Def, e: {V.Part.has(p, L.Def.name(d)) == b : Bool}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Is(Bool.or(b, rest)), ok: Sp.Part.In(ds, p), go: Is(rest) -> Sp.Known<ds, i>) -> Sp.Known<ds, i>:
  match b:
    case True{}:
      part_known(p, ds, i, d, at, e, ok)
    case False{}:
      go(h)

def parts_known(ps: List<&2, V.Part>, +ds: Defs(), +i: Nat, +d: Bk.Def, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Is(V.Parts.has(ps, L.Def.name(d))), ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p))) -> Sp.Known<ds, i>:
  match ps ok:
    case Nil{} _:
      K.ff(Sp.Known<ds, i>, h)
    case Con{+p, +rest} Sp.And{x, xs}:
      part_if(V.Part.has(p, L.Def.name(d)), p, V.Parts.has(rest, L.Def.name(d)), ds, i, d, {==}, at, h, x, y => parts_known(rest, ds, i, d, at, y, xs))

def got_known(b: Bool, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +ds: Defs(), +i: Nat, +d: Bk.Def, e: {V.Parts.has(ps, L.Def.name(d)) == b : Bool}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Is(Bool.or(b, O.Ones.has(ones, L.Def.name(d)))),
  ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p)), os: Sp.Ones.Ok(ds, ones)) -> Sp.Known<ds, i>:
  match b:
    case True{}:
      parts_known(ps, ds, i, d, at, e, ok)
    case False{}:
      Ok.known_of(ds, ones, L.Def.name(d), i, d, at, {==}, h, os)

def known_if(b: Bool, -ds: Defs(), -i: Nat, go: Is(b) -> Sp.Known<ds, i>) -> Sp.Known.if(b, ds, i):
  match b:
    case True{}:
      go({==})
    case False{}:
      Unit{}

def names_known(+ds: Defs(), rest: Defs(), +i: Nat, +js: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +e: {Pa.drop(ds, i) == rest : Defs()}, +ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p)), +os: Sp.Ones.Ok(ds, ones)) -> Sp.KnownsIn(ds, V.Names.known(js, ps, ones), i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      Sp.And{
        known_if(Th.Names.has(V.Names.known(js, ps, ones), k), ds, i, h => got_known(V.Parts.has(ps, k), ps, ones, ds, i, Bk.Def{k, T, v, o}, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, more, e), known_got(js, ps, ones, k, h), ok, os)),
        names_known(ds, more, 1n+i, js, ps, ones, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, more, e), ok, os)}

def none_known(-ds: Defs(), rest: Defs(), -i: Nat) -> Sp.KnownsIn(ds, Nil{}, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, more}:
      Sp.And{Unit{}, none_known(ds, more, 1n+i)}

# A new job
# ---------

def OldOk(+ds: Defs(), +p: V.Part, +step: Nat, +old: V.Part) -> Data:
  Sp.And<Sp.And<Sp.Part.Marked(old), Is(Bool.or(Nat.is_eq(step, 0n), V.Part.is_empty(old)))>, Sp.And<Is(Th.Names.within(Sp.Part.ks(old), Sp.Part.ks(p))), Sp.KnownsIn(ds, Sp.Part.ks(old), 0n, ds)>>

def old_ok(step: Nat, p: V.Part, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +ds: Defs(), ok: Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p)), os: Sp.Ones.Ok(ds, ones)) -> OldOk(ds, p, step, V.Part.known(step, ps, ones, p)):
  match step p:
    case 0n V.Part{+ks, s}:
      Sp.And{Sp.And{{==}, {==}}, Sp.And{known_within(ks, ps, ones), names_known(ds, ds, 0n, ks, ps, ones, Pa.drop_zero(ds), ok, os)}}
    case 1n+_ V.Part{ks, s}:
      Sp.And{Sp.And{{==}, {==}}, Sp.And{{==}, none_known(ds, ds, 0n)}}

type Known<-i: S.Instance, -world: World(), -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>> is Data:
  Known{ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p)), os: Sp.Ones.Ok(D.Instance.fill(i, world), ones)}

def job_of(+asked: Names(), +step: Nat, +i: S.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>) -> Sp.Job.Ok(i, world, x, V.Job.of(asked, step, i, x, parts, ones)):
  match h:
    case Known{ps, os}:
      Sp.And{{==}, old_ok(step, V.Names.part(asked, x), parts, ones, D.Instance.fill(i, world), ps, os)}

def job_fit(j: V.Job, +first: Names(), +step: Nat, +i: S.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.fit(j, first, step, i, x, parts, ones)):
  match j:
    case V.Job{asked, p, old, b, choices, True{}}:
      hj
    case V.Job{asked, p, old, b, choices, False{}}:
      job_of(first, step, i, world, x, parts, ones, h)

def job_plain(plain: Names(), j: V.Job, +first: Names(), +step: Nat, +i: S.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.plain(plain, j, first, step, i, x, parts, ones)):
  match plain:
    case Con{+k, +ks}:
      job_fit(V.Job.of(Con{k, ks}, step, i, x, parts, ones), first, step, i, world, x, parts, ones, h, job_of(Con{k, ks}, step, i, world, x, parts, ones, h))
    case Nil{}:
      job_fit(j, first, step, i, world, x, parts, ones, h, hj)

def job_pick(j: V.Job, plain: Unit -> Names(), +first: Names(), +step: Nat, +i: S.Instance, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: Known<i, world, parts, ones>, hj: Sp.Job.Ok(i, world, x, j)) -> Sp.Job.Ok(i, world, x, V.Job.pick(j, plain, first, step, i, x, parts, ones)):
  match j:
    case V.Job{+asked, +p, +old, +b, Nil{}, True{}}:
      hj
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      job_plain(plain(Unit{}), V.Job{asked, p, old, b, Nil{}, False{}}, first, step, i, world, x, parts, ones, h, hj)
    case V.Job{+asked, +p, +old, +b, Con{+c, +cs}, +fit}:
      job_plain(plain(Unit{}), V.Job{asked, p, old, b, Con{c, cs}, fit}, first, step, i, world, x, parts, ones, h, hj)

# The runs that wait
# ------------------

def Runs.Ok(+i: S.Instance, +world: World(), +x: Sh.Shelf, runs: List<&2, V.Run>) -> Data:
  Sp.Every(V.Run, runs, r => Sp.Run.Ok(i, world, x, r))

def Taken.Ok(+i: S.Instance, +world: World(), +x: Sh.Shelf, t: V.Taken) -> Data:
  match t:
    case V.Taken{r, runs, _}:
      Sp.And<Sp.Run.Ok(i, world, x, r), Runs.Ok(i, world, x, runs)>

def run_of(+j: V.Job, +i: S.Instance, +world: World(), +x: Sh.Shelf, h: Sp.Job.Ok(i, world, x, j)) -> Sp.Run.Ok(i, world, x, V.Run.of(j)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      Sp.And{h, A.fits.u32(U32.add(V.Step.units(step), V.Part.units(p, old)))}

def rest_ok(new: Bool, -r: V.Run, -runs: List<&2, V.Run>, -i: S.Instance, -world: World(), -x: Sh.Shelf, a: Sp.Run.Ok(i, world, x, r), b: Runs.Ok(i, world, x, runs)) -> Runs.Ok(i, world, x, V.Taken.rest(new, r, runs)):
  match new:
    case True{}:
      b
    case False{}:
      Sp.And{a, b}

def taken_if(less: Bool, -r: V.Run, t: V.Taken, -i: S.Instance, -world: World(), -x: Sh.Shelf, pr: Sp.Run.Ok(i, world, x, r), h: Taken.Ok(i, world, x, t)) -> Taken.Ok(i, world, x, V.Taken.if(less, r, t)):
  match less t h:
    case True{} V.Taken{s, more, new} Sp.And{a, b}:
      Sp.And{pr, rest_ok(new, s, more, i, world, x, a, b)}
    case False{} V.Taken{s, more, new} Sp.And{a, b}:
      Sp.And{a, Sp.And{pr, b}}

def take(runs: List<&2, V.Run>, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, -i: S.Instance, -world: World(), -x: Sh.Shelf, h: Runs.Ok(i, world, x, runs), n: Sp.Run.Ok(i, world, x, new)) -> Taken.Ok(i, world, x, V.Runs.take(runs, step, ks, c, open, new)):
  match runs h:
    case Nil{} _:
      Sp.And{n, Unit{}}
    case Con{+r, +rest} Sp.And{pr, ps}:
      taken_if(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))), r, V.Runs.take(rest, step, ks, c, open, new), i, world, x, pr, take(rest, step, ks, c, open, new, i, world, x, ps, n))

def best(+runs: List<&2, V.Run>, +step: Nat, j: V.Job, +open: Names(), +i: S.Instance, +world: World(), +x: Sh.Shelf, h: Runs.Ok(i, world, x, runs), n: Sp.Job.Ok(i, world, x, j)) -> Taken.Ok(i, world, x, V.Runs.best(runs, step, j, open)):
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      take(runs, step, asked, p, open, V.Run.of(V.Job{asked, p, old, b, choices, fit}), i, world, x, h, run_of(V.Job{asked, p, old, b, choices, fit}, i, world, x, n))
