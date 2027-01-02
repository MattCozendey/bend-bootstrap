# Link: the module of a source is that of a linked program
# ========================================================
#
# From the laws of ../numbers.bend. Mod: the program that the linker makes of a source, as the
# proofs see it (slots.bend). good: it is one of the functions of the source; bytes: its module
# is the one that the linker writes.

import Base
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/module.bend as M
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./object.bend as Oj
import ./slots.bend as Sl
import ./fits.bend as Fi
import ./valid.bend as Va
import ./fine.bend as Fn
import ./num_known.bend as Kn
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./laid.bend as La
import ./laid_good.bend as Lg
import ./laid_bytes.bend as Lb
import ./labels.bend as Lx
import ./world_of.bend as Wo
import ./source.bend as So
import ./module_laws.bend as ModuleLaws
import ../../../../Shared/proofs/u32.bend as U321
import ../../../Runtime/program.bend as Rup
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/shared.bend as Sd
import ./num_made.bend as Snum_ma
import ./labels_obj.bend as Lab
import ./labels_there.bend as Lab2
import ../../shared/proofs/sections.bend as Sec
import ../../shared/proofs/code.bend as Cod
import ../../shared/proofs/parts.bend as Par
import ../../../Spirv/Link/proofs/terms.bend as Te
import ./terms.bend as Te2

def Bs() -> Data:
  List<&2, Word(8n)>

def Funs() -> Data:
  List<&2, Nt.Fun>

# The program of a source
# -----------------------

# the runtime rs, with the functions ss that start the program
def Gs(+rs: Funs(), +ss: Funs()) -> Funs():
  List.append(&2, Nt.Fun, rs, ss)

def All(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>) -> Funs():
  Nt.Parts.funs(Lg.Parts(Gs(rs, ss), ps))

def Names(+nb: La.Ns(), +l: Lk.Linked) -> Bs():
  Te2.nat.count(nb, l)

# l: what the linker makes of the object rt of the runtime and the homes qs; nb: its functions;
# k: the module has the types of the functions of fewer than k words
def Mod(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat) -> Sl.Linked:
  +a = List.length(&2, Nt.Fun, Gs(rs, ss))
  Sl.Linked{La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}, k, a, 1n+a, Names(nb, l)}

# The laws of the numbers
# -----------------------

# Bend must not unfold l. So the types here have the words of the laws, also List<&2, Word(8n)>
def Small(+nb: La.Ns(), +l: Lk.Linked) -> Data:
  K.P2(K.Yes(N.fits(27n, List.length(&2, Nb.Slot, nb))), K.P2(K.Yes(N.fits(32n, 5n+Nb.Slots.size(nb))), K.P2(K.Yes(N.fits(32n, 11n+Sd.Name.len(Names(nb, l)))), K.Yes(U32.is_lt(Nb.Slots.top(nb, 0), 32768)))))

def small.of(+nb: La.Ns(), +l: Lk.Linked, h: K.Yes(N.fits(27n, List.length(&2, Nb.Slot, nb))) & K.Yes(N.fits(32n, Nat.add(5n, Nb.Slots.size(nb)))) &
  K.Yes(N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), Te2.nat.count(nb, l))))) & K.Yes(U32.is_lt(Nb.Slots.top(nb, 0), 32768))) -> Small(nb, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def fits.at(+l: Lk.Linked, +m: Lk.Linked, e: {l == m : Lk.Linked}, h: K.Yes(Lk.Linked.fits(l))) -> K.Yes(Lk.Linked.fits(m)):
  %e : K.Yes(Lk.Linked.fits(_))
  h

# How many words a function takes
# -------------------------------

# each function of ds takes fewer than k words; 1 + k: the largest type
def below(ds: Funs(), +fs: Funs(), +dp: List<&2, Nat>, +nb: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +k: Nat, +a: Lb.All(nb, hs, rt, ps, l), +et: {1n+k == Te2.to_nat.of2(nb) : Nat},
  p: Sl.Placed(ds, La.Slots.of(nb, hs), Nu.Nums{rt, ps, l}), +v0: K.Yes(Nt.Fun.all_valid(ds, fs, dp))) -> K.Yes(Fi.Below(ds, k)):
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +rest}:
      (e, more) = p
      -t1 = U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})))
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +b1 = Nat.is_lt(m, Nt.Fun.limit())
      +b2 = Nt.Ins.is_valid(c, m, fs, dp, Nt.Fn.depth(f, dp))
      +b3 = Nt.Fun.all_valid(rest, fs, dp)
      +v = {(%Nh.all.con(f, m, c, rest, fs, dp) : K.Yes(_); v0) : K.Yes(b1 && b2 && b3)}
      +hm = {K.lt.weak(m, Nt.Fun.limit(), K.and.l(b1, b2, K.and.l(b1 && b2, b3, v))) : K.Yes(Nat.is_le(m, Nt.Fun.limit()))}
      +q = {Lb.type.le(nb, Sl.Num(n, f), 0, Sl.Slot.fun{Nt.Fun{f, m, c}}, hs, rt, ps, l, a, e) : K.Yes(Nat.is_le(t1, Te2.to_nat.of2(nb)))}
      +w = {Equal.trans(Nat, t1, U32.to_nat(U32.from_nat(2n+m)), 2n+m,
        (%Fi.type.nat(m) : {t1 == U32.to_nat(_) : Nat}; %Va.put.type(f, m, c) : {t1 == U32.to_nat(_) : Nat}; {==}),
        U321.to.from(2n+m, N.fits.le(32n, 2n+m, 2n+Nt.Fun.limit(), K.le.both(1n+m, 1n+Nt.Fun.limit(), K.le.both(m, Nt.Fun.limit(), hm)), Va.limit.fits()))) : {t1 == 2n+m : Nat}}
      K.and.i(Nat.is_lt(m, k), Fi.Below(rest, k),
        K.le.lt(m, k, (%Equal.sym(Nat, 1n+k, Te2.to_nat.of2(nb), et) : K.Yes(Nat.is_le(2n+m, _)); %w : K.Yes(Nat.is_le(_, Te2.to_nat.of2(nb))); q : K.Yes(Nat.is_le(2n+m, 1n+k)))),
        below(rest, fs, dp, nb, hs, rt, ps, l, k, a, et, more, K.and.r(b1 && b2, b3, v)))

# A good program
# --------------

def made(-hs: La.Hs(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, -nb: La.Ns(), g: La.Given(hs, Nu.Nums{rt, qs, l}, nb)) -> Nu.Made(Nu.Nums{rt, qs, l}):
  (_, g1) = g
  (_, m) = g1
  m

# FACT
def good(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +dp: List<&2, Nat>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +o: K.Yes(Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))), +v: K.Yes(Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp)),
  +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +et: {1n+k == Te2.to_nat.of2(nb) : Nat}, m: Small(nb, l)) -> Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), All(rs, ss, ps)):
  (m1, r1) = m
  (m2, r2) = r1
  (m3, m4) = r2
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +hs = Fd.All(rs, ss, ps)
  -t1 = La.Slots.of(nb, hs)
  +x = List.length(&2, Nt.Fun, Gs(rs, ss))
  +p = {(+gs = List.append(&2, Nt.Fun, rs, ss); +ts = Hm.Funs(gs, Hm.Exports()); +hs = Fd.All(rs, ss, ps); Lg.placed.app(gs, Nt.Parts.funs(ps), La.Slots.of(nb, hs), n, Lg.placed.home(gs, n, hs, nb, Nt.Home.rt{}, ts, 0n, g, Fd.here(Nt.Home.rt{}, ts, Fd.Homes(ps)), Fd.upto(gs, Hm.Exports()), Fd.named.of(Nt.Home.rt{}, gs, ps, o)), Lg.placed.parts(ps, n, hs, nb, g, Fd.each.more(ps, Fd.Homes(ps), Nt.Home.rt{}, ts, Fd.named.no(Nt.Home.rt{}, gs, ps, o), Fd.each(ps, Fd.named.rest(Nt.Home.rt{}, gs, ps, o))), Fd.named.rest(Nt.Home.rt{}, gs, ps, o)))) : Sl.Placed(All(rs, ss, ps), t1, n)}
  (made(hs, rt, qs, l, nb, g), (p, (Lg.from(nb, rs, ss, ps),
    ((%K.add.zero(x) : {Sl.At(t1, _) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 0n, Sl.Slot.alloc{}, {==})),
    ((%Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x, K.add.succ(x, 0n), (%K.add.zero(x) : {1n+Nat.add(x, 0n) == 1n+_ : Nat}; {==})) : {Sl.At(t1, _) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 1n, Sl.Slot.run{}, {==})),
    ((%Equal.sym(Nat, List.length(&2, Sl.Slot, t1), List.length(&2, Nb.Slot, nb), La.of.len(nb, hs)) : K.Yes(N.fits(27n, _)); m1),
    (below(All(rs, ss, ps), All(rs, ss, ps), dp, nb, hs, rt, qs, l, k, a, et, p, v),
    (K.lt.weak(k, Nt.Fun.limit(), K.lt.pred(k, Nt.Fun.limit(), (%Equal.sym(Nat, 1n+k, Te2.to_nat.of2(nb), et) : K.Yes(Nat.is_lt(_, Nt.Fun.limit())); (%K.prev.eq(U32.to_nat(32768), Nt.Fun.limit(), {==}) : K.Yes(Nat.is_lt(Te2.to_nat.of2(nb), _)); Q.lt.nat(Nb.Slots.top(nb, 0), 32768, m4))))),
    ((%Lb.size(nb, hs, rt, qs, l, a) : K.Yes(N.fits(32n, 5n+_)); m2), (m3,
    (%K.add.comm(x, 3n) : {Sl.At(t1, _) == Some{Sl.Slot.load{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 3n, Sl.Slot.load{}, {==}))))))))))))

def codes.len(ds: Funs(), +r: Hm.Ss()) -> {List.length(&2, Em.Body, Hm.Codes(Hm.Funs(ds, r))) == Nat.add(List.length(&2, Nt.Fun, ds), List.length(&2, Em.Body, Hm.Codes(r))) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %codes.len(rest, r) : {1n+List.length(&2, Em.Body, Hm.Codes(Hm.Funs(rest, r))) == 1n+_ : Nat}
      {==}

# with any names for the parts of a linked program
def of.all(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb),
  +o: K.Yes(Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))), +v: K.Yes(Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp)), +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), m: Small(nb, l),
  +er: {rt == Hm.Obj(Hm.Funs(Gs(rs, ss), Hm.Exports())) : Ob.Obj}, +ew: {w == Nb.Slots.module(nb, rt, qs, l) : List<&2, Word(8n)>}, +lb: Wo.Labs(All(rs, ss, ps), Nu.Nums{rt, qs, l}), +ef: {All(rs, ss, ps) == So.Funs(Rup.Source{rs, ss, ps}) : Funs()}) -> So.Of(Rup.Source{rs, ss, ps}, w):
  +t8 = Te2.nat.count(nb, l)
  +t7 = Nb.Slots.module(nb, rt, qs, l)
  +t6 = La.Slots.of(nb, Fd.All(rs, ss, ps))
  +t5: Nu.Nums = Nu.Nums{rt, qs, l}
  +t = Te2.to_nat.of2(nb)
  +k = Nat.sub(t, 1n)
  +t3 = Mod(rs, ss, ps, rt, qs, l, nb, k)
  -t2 = Mp.Mod(k, Sl.Slots.fns(t6, t5), List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), t8)
  +et = {K.le.sub(1n, t, Lb.type.le(nb, Nat.add(List.length(&2, Nt.Fun, Gs(rs, ss)), 1n), 0, Sl.Slot.run{}, Fd.All(rs, ss, ps), rt, qs, l, a, Lg.export(rs, ss, ps, t5, nb, g, 1n, Sl.Slot.run{}, {==}))) : {1n+k == t : Nat}}
  (t3,
    ((%ef : Sl.Good(t3, _); good(rs, ss, ps, rt, qs, l, nb, k, dp, g, o, v, a, et, m)),
     ((%ef : Wo.Labs(_, t5); lb),
      (%{(+hs = Fd.All(rs, ss, ps); +n = {t5 : Nu.Nums}; +ts = La.Slots.of(nb, hs); +fs = Sl.Slots.fns(ts, n); +x = List.length(&2, Nt.Fun, Gs(rs, ss)); +ns = t8; +sn = Md.Names.section(ns); -t4 = Nb.Slots.code(nb, rt, qs, l, sn); +j = List.length(&2, Nb.Slot, nb); +z = Nb.Slots.size(nb); +t = Te2.to_nat.of2(nb); +m = M.Mod.bytes(Mp.Mod(k, fs, x, 1n+x, ns)); %{(%{{==} : {Sl.Linked{t6, t5, k, List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), t8} == t3 : Sl.Linked}} : {t2 == Sl.Linked.mod(_) : M.Mod}; Sl.mod.is(t6, t5, k, List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), t8)) : {t2 == Sl.Linked.mod(t3) : M.Mod}} : {t7 == M.Mod.bytes(_) : List<&2, Word(8n)>}; %K.heads.eq(Word(8n), Te2.bytes.top(nb, rt, qs, l), t7, {==}) : {_ == m : List<&2, Word(8n)>}; %Equal.sym(Nat, Nat.sub(Lk.Obj.count(rt), 4n), x, (+ts2 = Hm.Funs(Gs(rs, ss), Hm.Exports()); -t1 = List.length(&2, Ob.Body, Oj.Obj.bs(Hm.Obj(ts2))); +n2 = Nu.Nums.none(); +x2 = List.length(&2, Nt.Fun, Gs(rs, ss)); +cs = Hm.Codes(ts2); +e = {Equal.trans(Nat, Lk.Obj.count(Hm.Obj(ts2)), t1, 4n+x2, {\{Ob.Obj: _ => _ => _ => _ => {==}; \{}} : @o2: Ob.Obj -> {Lk.Obj.count(o2) == List.length(&2, Ob.Body, Oj.Obj.bs(o2)) : Nat}}(Hm.Obj(ts2)), (%K.add.comm(x2, 4n) : {t1 == _ : Nat}; %codes.len(Gs(rs, ss), Hm.Exports()) : {t1 == _ : Nat}; %K.add.zero(List.length(&2, Em.Body, cs)) : {t1 == _ : Nat}; %K.rev.len(Em.Body, cs, Nil{}) : {t1 == _ : Nat}; Lg.all.len(Oj.Obj.bs(Hm.Obj(ts2)), K.rev(Em.Body, cs, Nil{}), n2, Oj.Obj.tabs(Hm.Obj(ts2)), Hm.raw(ts2, n2)))) : {Lk.Obj.count(Hm.Obj(ts2)) == 4n+x2 : Nat}}; %Equal.sym(Ob.Obj, rt, Hm.Obj(ts2), er) : {Nat.sub(Lk.Obj.count(_), 4n) == x2 : Nat}; %Equal.sym(Nat, Lk.Obj.count(Hm.Obj(ts2)), 4n+x2, e) : {Nat.sub(_, 4n) == x2 : Nat}; K.sub.zero(x2))) : {Md.Module.bytes(t, j, Nb.Slots.types(nb), _, 1n+_, z, t4) == m : List<&2, Word(8n)>}; %et : {Md.Module.bytes(_, j, Nb.Slots.types(nb), x, 1n+x, z, t4) == m : List<&2, Word(8n)>}; %Equal.sym(Bs(), Nb.Slots.types(nb), It.bytes.types(fs), Lb.types(nb, hs, rt, qs, l, a)) : {Md.Module.bytes(1n+k, j, _, x, 1n+x, z, t4) == m : List<&2, Word(8n)>}; %Equal.sym(Bs(), t4, F.Fns.bytes(fs, sn), Lb.code(nb, hs, rt, qs, l, sn, a)) : {Md.Module.bytes(1n+k, j, It.bytes.types(fs), x, 1n+x, z, _) == m : List<&2, Word(8n)>}; Mp.bytes(k, fs, x, 1n+x, ns, j, z, Equal.sym(Nat, List.length(&2, F.Fn, fs), j, (%La.of.len(nb, hs) : {List.length(&2, F.Fn, fs) == _ : Nat}; Fn.fns.len(ts, n))), Lb.size(nb, hs, rt, qs, l, a))) : {t7 == M.Mod.bytes(Sl.Linked.mod(t3)) : List<&2, Word(8n)>}} : {w == _ : List<&2, Word(8n)>}; ew))))

# Bend does not unfold two linked programs when their fields are compared one by one
def Same(c: Lk.Linked, d: Lk.Linked) -> Data:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      K.P2({a1 == b1 : Ob.Obj}, K.P2({a2 == b2 : Lk.Homes<Lk.Member>}, K.P2({a3 == b3 : Lk.Labels}, K.P2({a4 == b4 : Nat}, {a5 == b5 : Lk.Pages}))))

def source.linked(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>) -> {Ls.Source.linked(Rup.Source{rs, ss, ps}) == Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) : Lk.Linked}:
  Snum_ma.eq(Ls.Source.linked(Rup.Source{rs, ss, ps}), Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), ({==}, ({==}, ({==}, ({==}, {==})))))

def named(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +dp: List<&2, Nat>, h: K.Yes(Nt.Program.is_valid(Rup.Source.program(Rup.Source{rs, ss, ps}), dp))) -> K.Yes(Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))):
  +fs = All(rs, ss, ps)
  +b1 = Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))
  +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  +b4 = Nt.Fun.all_valid(fs, fs, dp)
  +h1 = {h : K.Yes((b1 && b2 && b3 && b4))}
  K.and.l(b1, b2, K.and.l(b1 && b2, b3, K.and.l(b1 && b2 && b3, b4, h1)))

def of.source(+c: Rup.Source, +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: K.Yes(Te.is_valid.program(c, dp)), made: {Lk.Linked.module(Ls.Source.linked(c)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  match c:
    case Rup.Source{+rs, +ss, +ps}:
      +t9 = named(rs, ss, ps, dp, valid)
      -t7 = Hm.Obj(Hm.Funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports()))
      +t6 = Ls.Parts.objs(ps)
      +t5 = Lk.Runtime.with(Ob.Obj.of(rs), ss)
      +t4 = source.linked(rs, ss, ps)
      +t1 = Ls.Source.linked(c)
      +t8 = Nb.Linked.slots(t1)
      -t2 = K.P2(K.Yes(Lk.Linked.fits(t1)), {Lk.Linked.bytes(t1) == w : List<&2, Word(8n)>})
      {\{Tuple: +fits => ew => (+rt = t5; +qs = t6; +t3 = Nb.Parts.linked(rt, qs); +t10 = fits.at(t1, t3, t4, fits); +nb = t8; +hs = Fd.All(rs, ss, ps); +new = Fd.new.of(ps, [Nb.Part{Nt.Home.rt{}, rt}], Fd.named.rest(Nt.Home.rt{}, Gs(rs, ss), ps, t9), Fd.apart.more(ps, Nil{}, Nt.Home.rt{}, rt, Fd.named.no(Nt.Home.rt{}, Gs(rs, ss), ps, t9), Fd.apart.none(ps))); +eh = {(%Equal.sym(Ob.Obj, t5, t7, Hm.obj.rt(rs, ss)) : {Nu.Homes(_, t6) == Fd.Objs(Fd.All(rs, ss, ps)) : List<&2, Nb.Part>}; Equal.cong(List<&2, Nb.Part>, List<&2, Nb.Part>, x => Con{Nb.Part{Nt.Home.rt{}, t7}, x}, t6, Fd.Objs(Fd.Homes(ps)), Fd.objs.of(ps))) : {Nu.Homes(t5, t6) == Fd.Objs(Fd.All(rs, ss, ps)) : List<&2, Nb.Part>}}; +g = {(eh, ({==}, (t4, (new, fits)))) : La.Given(hs, Nu.Nums{rt, qs, t1}, nb)}; of.all(rs, ss, ps, rt, qs, t1, nb, dp, w, g, t9, K.p2.fst(K.Yes(Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp)), K.P2(K.Yes(Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)), K.Yes(Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.run()}, 2n))), So.valid(c, dp, valid)), Lb.all(nb, hs, rt, qs, t1, eh, (%Equal.sym(La.Ns(), nb, t8, {==}) : Kn.Slots.known(_, Con{Nb.Part{Nt.Home.rt{}, rt}, qs}); %Equal.sym(Lk.Linked, t1, t3, t4) : Kn.Slots.known(Nb.Linked.slots(_), Con{Nb.Part{Nt.Home.rt{}, rt}, qs}); Kn.slots.known(rt, qs, new, t10))), (%Equal.sym(La.Ns(), nb, t8, {==}) : Small(_, t1); %Equal.sym(Lk.Linked, t1, t3, t4) : Small(Nb.Linked.slots(_), _); small.of(Nb.Linked.slots(t3), t3, Nb.a_module_that_fits_is_small(rt, qs, new, t10))), Hm.obj.rt(rs, ss), (%ew : {_ == Nb.Slots.module(nb, rt, qs, t1) : List<&2, Word(8n)>}; (%Equal.sym(La.Ns(), nb, t8, {==}) : {Lk.Linked.bytes(t1) == Nb.Slots.module(_, rt, qs, t1) : List<&2, Word(8n)>}; %Equal.sym(Lk.Linked, t1, t3, t4) : {Lk.Linked.bytes(_) == Nb.Slots.module(Nb.Linked.slots(_), rt, qs, _) : List<&2, Word(8n)>}; Nb.the_module_is_its_functions(rt, qs, new, t10))), (+rt = t5; +qs = t6; +n = {Nu.Nums{rt, qs, t1} : Nu.Nums}; +e = {{==} : {Nb.Parts.find(Nu.Homes(rt, qs), Nt.Home.rt{}) == Some{rt} : Maybe<&2, Ob.Obj>}}; Lx.app(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps), n, Lx.app(rs, ss, n, Lx.codes(rs, rt, qs, t1, Nt.Home.rt{}, rt, e, (+gs = Oj.Funs.put(rs); +hs = Oj.Funs.put(ss); +o = Ob.Obj.empty(); %Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(hs, Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Lab.Codes(gs, Lk.Obj.labels(Oj.adds(Lab.Exports(), _))); %Equal.sym(Ob.Obj, Ob.Obj.of(rs), Oj.adds(gs, o), Oj.funs(rs, o)) : Lab.Codes(gs, Lk.Obj.labels(Oj.adds(Lab.Exports(), Oj.adds(hs, _)))); %Lab.adds.app(hs, Lab.Exports(), Oj.adds(gs, o)) : Lab.Codes(gs, Lk.Obj.labels(_)); Lab.adds.it(gs, List.append(&2, Em.Body, hs, Lab.Exports()), o))), Lx.codes(ss, rt, qs, t1, Nt.Home.rt{}, rt, e, (%Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(Oj.Funs.put(ss), Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Lab.Codes(Oj.Funs.put(ss), Lk.Obj.labels(Oj.adds(Lab.Exports(), _))); Lab.adds.it(Oj.Funs.put(ss), Lab.Exports(), Ob.Obj.of(rs))))), Lx.homes(ps, rt, qs, t1, (+qs = {[Nb.Part{Nt.Home.rt{}, rt}] : Lab2.Parts()}; Lab2.each.more(ps, t6, Nt.Home.rt{}, rt, qs, {==}, new, Lab2.each(ps, qs, new)))))), {==})); \{}} : @q2: t2 -> So.Of(Rup.Source{rs, ss, ps}, w)}(Sz.bool.of(Lk.Linked.fits(t1), b => @h2: {Lk.Linked.module.if(b, t1) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> t2, e => h2 => (e, K.some.inj(List<&2, Word(8n)>, Lk.Linked.bytes(t1), w, h2)), e => h2 => K.none.some(List<&2, Word(8n)>, t2, w, h2))(made))

# FACT: what the laws of ../spec.bend need of the linker
def of(+c: Rup.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: K.Yes(Te.is_valid.program(c, ds)), +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  of.source(c, ds, w, valid, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(Ls.Source.linked(c)), Ls.Source.module(c), {==}) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; made))
