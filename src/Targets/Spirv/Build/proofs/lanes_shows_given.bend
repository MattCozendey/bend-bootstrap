import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Model/shared/memory.bend as Mm
import ./lanes_given.bend as Gi
import ./lanes_more_count.bend as Mco
import ./lanes_now.bend as N
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta
import ./lanes_state.bend as S

# The last entry is given, after frames that waited have got entries
# ==================================================================
#
# LEMMA later: when the word 21 is not 0, the words 20 and 44 are the same, so nothing was noted: no entry is new.

def Es() -> Data:
  List<&2, S.Entry>

def noted.nil(xs: Rl.News(), +zs: Ta.Noteds(), h: Gc.Le(Ta.Lens(Ta.All(xs, zs)), 0n)) -> {xs == Nil{} : Rl.News()}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} h:
      K.ff({Con{x, rest} == Nil{} : Rl.News()}, h)

def none(+own: Maybe<&2, S.Own>, +es: Es(), +xs: Rl.News(), +zs: Ta.Noteds(), +u: Mm.Buffers, +two: Nat, +f: Pc.Fits(N.Task.count(own, es, Ta.All(xs, zs))), +l20: S.Link.is(u, two, 20, Gr.U(N.Task.count(own, es, Ta.All(xs, zs)))), c: N.Entries.count(u, two, S.Own.count(own), es), j: N.Joined(u, two)) -> {xs == Nil{} : Rl.News()}:
  match c j:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{_, Tuple{_, Tuple{+le, Tuple{+l44, _}}}}}}} Tuple{+x, Tuple{+a, Tuple{+b, _}}}:
      +o = S.Own.count(own)
      +d = Ta.Len(ds)
      +t = Ta.Len(os)
      +el = {Equal.trans(Nat, Ta.Len(es), Ta.Len(List.append(&2, S.Entry, ds, os)), Nat.add(d, t), Equal.cong(Es(), Nat, z => Ta.Len(z), es, List.append(&2, S.Entry, ds, os), e), Ta.len.app(ds, os)) : {Ta.Len(es) == Nat.add(d, t) : Nat}}
      +ld = {K.le.trans(Nat.add(o, d), Nat.add(o, Nat.add(d, t)), 24n, K.le.mono(o, d, Nat.add(d, t), K.le.add(d, t)), K.le.trans(Nat.add(o, Nat.add(d, t)), 8n, 24n, (%el : Gc.Le(Nat.add(o, _), 8n); le), {==})) : Gc.Le(Nat.add(o, d), 24n)}
      +n = N.Task.count(own, es, Ta.All(xs, zs))
      +w = {Equal.trans(U32, Gr.U(n), x, Gr.U(Nat.add(o, d)), Mco.some(S.Link(u, two, 20), Gr.U(n), x, l20, a), Mco.some(S.Link(u, two, 44), x, Gr.U(Nat.add(o, d)), b, l44)) : {Gr.U(n) == Gr.U(Nat.add(o, d)) : U32}}
      +q = {Mco.nat.same(n, Nat.add(o, d), f, Mco.fits(Nat.add(o, d), ld), w) : {n == Nat.add(o, d) : Nat}}
      noted.nil(xs, zs, Gi.none(o, d, t, Ta.Lens(Ta.All(xs, zs)), (%el : Gc.Le(Nat.add(Nat.add(o, _), Ta.Lens(Ta.All(xs, zs))), Nat.add(o, d)); (%q : Gc.Le(n, _); K.le.refl(n)))))

def later.of(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +k: Bool, +fs: List<&2, S.Frames()>, +es: Es(), +xs: Rl.News(), +zs: Ta.Noteds(), +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +z: U32, +lu: S.Link.is(u, two, 21, z), +lv: S.Link.is(v, two, 21, z), +f: Pc.Fits(N.Task.count(own, es, Ta.All(xs, zs))),
  +l20: S.Link.is(u, two, 20, Gr.U(N.Task.count(own, es, Ta.All(xs, zs)))), +n: N.Entries.count(u, two, S.Own.count(own), es), j: N.Join.now(u, two, c, k, fs), g: N.Join.given(u, two, es)) -> N.Join.given(v, two, Ta.Es(es, xs, a)):
  match j g:
    case _ Inl{+e}:
      Inl{(%Mco.some(S.Link(u, two, 21), z, 0, lu, e) : S.Link.is(v, two, 21, _); lv)}
    case Inr{Tuple{+e, _}} _:
      Inl{(%Mco.some(S.Link(u, two, 21), z, 0, lu, e) : S.Link.is(v, two, 21, _); lv)}
    case Inl{Tuple{_, Tuple{jd, _}}} Inr{+g}:
      Inr{(%Equal.sym(Rl.News(), xs, Nil{}, none(own, es, xs, zs, u, two, f, l20, n, jd)) : N.Last.given(Ta.Es(es, _, a)); (%Equal.sym(Es(), List.append(&2, S.Entry, es, Nil{}), es, K.app.nil(S.Entry, es)) : N.Last.given(_); g))}

# LEMMA. z: the word 21, before and after
def later(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Es(), +xs: Rl.News(), +zs: Ta.Noteds(), +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, +z: U32, +lu: S.Link.is(u, two, 21, z), +lv: S.Link.is(v, two, 21, z), +f: Pc.Fits(N.Task.count(own, es, Ta.All(xs, zs))), h: N.Task.words(own, c, w, es, Ta.All(xs, zs), Nil{}, u, two, cs, s)) -> N.Join.given(v, two, Ta.Es(es, xs, a)):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+n, Tuple{+l20, Tuple{_, Tuple{_, Tuple{Tuple{+j, +g}, _}}}}}:
      later.of(own, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs)))), es, xs, zs, a, u, v, two, z, lu, lv, f, (%K.add.zero(N.Task.count(own, es, Ta.All(xs, zs))) : S.Link.is(u, two, 20, Gr.U(_)); l20), n, j, g)
