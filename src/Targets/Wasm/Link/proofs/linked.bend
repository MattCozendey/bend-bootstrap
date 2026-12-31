# Link: the module of a source is that of a linked program
# ========================================================
#
# From the laws of ../numbers.bend. Mod: the program that the linker makes of a source, as the
# proofs see it (slots.bend). good: it is one of the functions of the source; bytes: its module
# is the one that the linker writes.

import Base
import ../../tuning.bend as Tune
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Runtime/impl.bend as Rt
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
import ../../../shared/homes.bend as Shm
import ../../../shared/label.bend as Slb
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
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nms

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
  By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))

# l: what the linker makes of the object rt of the runtime and the homes qs; nb: its functions;
# k: the module has the types of the functions of fewer than k words
def Mod(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat) -> Sl.Linked:
  +a = List.length(&2, Nt.Fun, Gs(rs, ss))
  Sl.Linked{La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}, k, a, 1n+a, Names(nb, l)}

# The laws of the numbers
# -----------------------

# Bend must not unfold l. So the types here have the words of the laws, also List<&2, Word(8n)>
def Small(+nb: La.Ns(), +l: Lk.Linked) -> Data:
  K.P2({N.fits(Nms.n27(), List.length(&2, Nb.Slot, nb)) == True{} : Bool}, K.P2({N.fits(Nms.n32(), 5n+Nb.Slots.size(nb)) == True{} : Bool}, K.P2({N.fits(Nms.n32(), 11n+F.len(Names(nb, l))) == True{} : Bool}, {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool})))

def small.of(+nb: La.Ns(), +l: Lk.Linked, h: {N.fits(Nms.n27(), List.length(&2, Nb.Slot, nb)) == True{} : Bool} & {N.fits(Nms.n32(), Nat.add(5n, Nb.Slots.size(nb))) == True{} : Bool} &
  {N.fits(Nms.n32(), Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))))) == True{} : Bool} & {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}) -> Small(nb, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def fits.at(+l: Lk.Linked, +m: Lk.Linked, e: {l == m : Lk.Linked}, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.fits(m) == True{} : Bool}:
  %e : {Lk.Linked.fits(_) == True{} : Bool}
  h

def small(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Small(nb, l):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Small(_, l)
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Small(Nb.Linked.slots(_), _)
  small.of(Nb.Linked.slots(Nb.Parts.linked(rt, ps)), Nb.Parts.linked(rt, ps), Nb.a_module_that_fits_is_small(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits)))

def module(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  {Lk.Linked.bytes(l) == Nb.Slots.module(nb, rt, ps, l) : List<&2, Word(8n)>}:
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : {Lk.Linked.bytes(l) == Nb.Slots.module(_, rt, ps, l) : List<&2, Word(8n)>}
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : {Lk.Linked.bytes(_) == Nb.Slots.module(Nb.Linked.slots(_), rt, ps, _) : List<&2, Word(8n)>}
  Nb.the_module_is_its_functions(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

def known(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Kn.Slots.known(nb, Con{Pt.Part{Nt.Home.rt{}, rt}, ps}):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Kn.Slots.known(_, Con{Pt.Part{Nt.Home.rt{}, rt}, ps})
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Kn.Slots.known(Nb.Linked.slots(_), Con{Pt.Part{Nt.Home.rt{}, rt}, ps})
  Kn.slots.known(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

# How many words a function takes
# -------------------------------

# each function of ds takes fewer than k words; 1 + k: the largest type
def below(ds: Funs(), +fs: Funs(), +dp: List<&2, Nat>, +nb: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +k: Nat, +a: Lb.All(nb, hs, rt, ps, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat},
  p: Sl.Placed(ds, La.Slots.of(nb, hs), Nu.Nums{rt, ps, l}), +v0: {Nt.Fun.all_valid(ds, fs, dp) == True{} : Bool}) -> {Fi.Below(ds, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +rest}:
      (e, more) = p
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +b1 = Nat.is_lt(m, Nt.Fun.limit())
      +b2 = Nt.Ins.is_valid(c, m, fs, dp, Nt.Fn.depth(f, dp))
      +b3 = Nt.Fun.all_valid(rest, fs, dp)
      +v = {(%Nh.all.con(f, m, c, rest, fs, dp) : {_ == True{} : Bool}; v0) : {b1 && b2 && b3 == True{} : Bool}}
      +hm = {K.lt.weak(m, Nt.Fun.limit(), K.and.l(b1, b2, K.and.l(b1 && b2, b3, v))) : {Nat.is_le(m, Nt.Fun.limit()) == True{} : Bool}}
      +q = {Lb.type.le(nb, Sl.Num(n, f), 0, Sl.Slot.fun{Nt.Fun{f, m, c}}, hs, rt, ps, l, a, e) : {Nat.is_le(U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}}
      +w = {Equal.trans(Nat, U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(U32.from_nat(2n+m)), 2n+m,
        Equal.cong(U32, Nat, x => U32.to_nat(x), Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), U32.from_nat(2n+m), Equal.trans(U32, Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), Em.Type.words(m), U32.from_nat(2n+m), Va.put.type(f, m, c), Fi.type.nat(m))),
        U321.to.from(2n+m, N.fits.le(Nms.n32(), 2n+m, 2n+Nt.Fun.limit(), K.le.both(1n+m, 1n+Nt.Fun.limit(), K.le.both(m, Nt.Fun.limit(), hm)), Va.limit.fits()))) : {U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))) == 2n+m : Nat}}
      K.and.i(Nat.is_lt(m, k), Fi.Below(rest, k),
        K.le.lt(m, k, (%Equal.sym(Nat, 1n+k, U32.to_nat(Nb.Slots.top(nb, 0)), et) : {Nat.is_le(2n+m, _) == True{} : Bool}; %w : {Nat.is_le(_, U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}; q : {Nat.is_le(2n+m, 1n+k) == True{} : Bool})),
        below(rest, fs, dp, nb, hs, rt, ps, l, k, a, et, more, K.and.r(b1 && b2, b3, v)))

# A good program
# --------------

def made(-hs: La.Hs(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, -nb: La.Ns(), g: La.Given(hs, Nu.Nums{rt, qs, l}, nb)) -> Nu.Made(Nu.Nums{rt, qs, l}):
  (_, g1) = g
  (_, m) = g1
  m

# FACT
def good(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +dp: List<&2, Nat>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool},
  +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat}, m: Small(nb, l)) -> Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), All(rs, ss, ps)):
  (m1, r1) = m
  (m2, r2) = r1
  (m3, m4) = r2
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +hs = Fd.All(rs, ss, ps)
  +x = List.length(&2, Nt.Fun, Gs(rs, ss))
  +p = {Lg.placed(rs, ss, ps, n, nb, g, o) : Sl.Placed(All(rs, ss, ps), La.Slots.of(nb, hs), n)}
  (made(hs, rt, qs, l, nb, g), (p, (Lg.from(nb, rs, ss, ps),
    ((%K.add.zero(x) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 0n, Sl.Slot.alloc{}, {==})),
    ((%Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x, K.add.succ(x, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(x, 0n), x, K.add.zero(x))) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 1n, Sl.Slot.run{}, {==})),
    ((%Equal.sym(Nat, List.length(&2, Sl.Slot, La.Slots.of(nb, hs)), List.length(&2, Nb.Slot, nb), La.of.len(nb, hs)) : {N.fits(Nms.n27(), _) == True{} : Bool}; m1),
    (below(All(rs, ss, ps), All(rs, ss, ps), dp, nb, hs, rt, qs, l, k, a, et, p, v),
    (K.lt.weak(k, Nt.Fun.limit(), K.lt.pred(k, Nt.Fun.limit(), (%Equal.sym(Nat, 1n+k, U32.to_nat(Nb.Slots.top(nb, 0)), et) : {Nat.is_lt(_, Nt.Fun.limit()) == True{} : Bool}; (%Nh.limit.is() : {Nat.is_lt(U32.to_nat(Nb.Slots.top(nb, 0)), _) == True{} : Bool}; Q.lt.nat(Nb.Slots.top(nb, 0), 32768, m4))))),
    ((%Lb.size(nb, hs, rt, qs, l, a) : {N.fits(Nms.n32(), 5n+_) == True{} : Bool}; m2), (m3,
    (%K.add.comm(x, 3n) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.load{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 3n, Sl.Slot.load{}, {==}))))))))))))

# Its bytes
# ---------

def count.of(o: Ob.Obj) -> {Lk.Obj.count(o) == List.length(&2, Ob.Body, Oj.Obj.bs(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

def codes.len(ds: Funs(), +r: Hm.Ss()) -> {List.length(&2, Em.Body, Hm.Codes(Hm.Funs(ds, r))) == Nat.add(List.length(&2, Nt.Fun, ds), List.length(&2, Em.Body, Hm.Codes(r))) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Em.Body, Hm.Codes(Hm.Funs(rest, r))), Nat.add(List.length(&2, Nt.Fun, rest), List.length(&2, Em.Body, Hm.Codes(r))), codes.len(rest, r))

# the runtime with the functions gs has four more: the exports
def count(+gs: Funs(), +rt: Ob.Obj, +er: {rt == Hm.Obj(Hm.Funs(gs, Hm.Exports())) : Ob.Obj}) -> {Nat.sub(Lk.Obj.count(rt), 4n) == List.length(&2, Nt.Fun, gs) : Nat}:
  +ts = Hm.Funs(gs, Hm.Exports())
  +n = Nu.Nums.none()
  +x = List.length(&2, Nt.Fun, gs)
  +cs = Hm.Codes(ts)
  +e = {Equal.trans(Nat, Lk.Obj.count(Hm.Obj(ts)), List.length(&2, Ob.Body, Oj.Obj.bs(Hm.Obj(ts))), 4n+x, count.of(Hm.Obj(ts)),
    Equal.trans(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Hm.Obj(ts))), List.length(&2, Em.Body, K.rev(Em.Body, cs, Nil{})), 4n+x, Lg.all.len(Oj.Obj.bs(Hm.Obj(ts)), K.rev(Em.Body, cs, Nil{}), n, Oj.Obj.tabs(Hm.Obj(ts)), Hm.raw(ts, n)),
      Equal.trans(Nat, List.length(&2, Em.Body, K.rev(Em.Body, cs, Nil{})), Nat.add(List.length(&2, Em.Body, cs), 0n), 4n+x, K.rev.len(Em.Body, cs, Nil{}),
        Equal.trans(Nat, Nat.add(List.length(&2, Em.Body, cs), 0n), List.length(&2, Em.Body, cs), 4n+x, K.add.zero(List.length(&2, Em.Body, cs)),
          Equal.trans(Nat, List.length(&2, Em.Body, cs), Nat.add(x, 4n), 4n+x, codes.len(gs, Hm.Exports()),
            K.add.comm(x, 4n)))))) :
    {Lk.Obj.count(Hm.Obj(ts)) == 4n+x : Nat}}
  %Equal.sym(Ob.Obj, rt, Hm.Obj(ts), er) : {Nat.sub(Lk.Obj.count(_), 4n) == x : Nat}
  %Equal.sym(Nat, Lk.Obj.count(Hm.Obj(ts)), 4n+x, e) : {Nat.sub(_, 4n) == x : Nat}
  K.sub.zero(x)

# The two modules, unfolded. Each stands alone: in a goal with other terms, the kernel in Lean
# compares their bytes, and computes each part of them many times
def mod.is(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat) ->
  {Mp.Mod(k, Sl.Slots.fns(La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}), List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))) == Sl.Linked.mod(Mod(rs, ss, ps, rt, qs, l, nb, k)) : M.Mod}:
  %{{==} : {Sl.Linked{La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}, k, List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))} == Mod(rs, ss, ps, rt, qs, l, nb, k) : Sl.Linked}} : {Mp.Mod(k, Sl.Slots.fns(La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}), List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))) == Sl.Linked.mod(_) : M.Mod}
  Sl.mod.is(La.Slots.of(nb, Fd.All(rs, ss, ps)), Nu.Nums{rt, qs, l}, k, List.length(&2, Nt.Fun, Gs(rs, ss)), 1n+List.length(&2, Nt.Fun, Gs(rs, ss)), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l)))

def module.is(+rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns()) ->
  {Md.Module.bytes(U32.to_nat(Nb.Slots.top(nb, 0)), List.length(&2, Nb.Slot, nb), Nb.Slots.types(nb), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nb.Slots.size(nb), Nb.Slots.code(nb, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))))) == Nb.Slots.module(nb, rt, qs, l) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Module.bytes(U32.to_nat(Nb.Slots.top(nb, 0)), List.length(&2, Nb.Slot, nb), Nb.Slots.types(nb), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nb.Slots.size(nb), Nb.Slots.code(nb, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))))), Nb.Slots.module(nb, rt, qs, l), {==})

# the law's name of the type
def byte.list(-a: Mp.Bs(), -b: Mp.Bs(), h: {a == b : Mp.Bs()}) -> {a == b : List<&2, Word(8n)>}:
  h

def list.byte(-a: So.Bs(), -b: So.Bs(), h: {a == b : List<&2, Word(8n)>}) -> {a == b : So.Bs()}:
  h

# FACT: what the law says that the linker writes
def bytes(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +er: {rt == Hm.Obj(Hm.Funs(Gs(rs, ss), Hm.Exports())) : Ob.Obj}, +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat}) ->
  {Nb.Slots.module(nb, rt, qs, l) == M.Mod.bytes(Sl.Linked.mod(Mod(rs, ss, ps, rt, qs, l, nb, k))) : List<&2, Word(8n)>}:
  +hs = Fd.All(rs, ss, ps)
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +ts = La.Slots.of(nb, hs)
  +fs = Sl.Slots.fns(ts, n)
  +x = List.length(&2, Nt.Fun, Gs(rs, ss))
  +ns = By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))
  +sn = Md.Names.section(ns)
  +j = List.length(&2, Nb.Slot, nb)
  +z = Nb.Slots.size(nb)
  +t = U32.to_nat(Nb.Slots.top(nb, 0))
  +m = M.Mod.bytes(Mp.Mod(k, fs, x, 1n+x, ns))
  %mod.is(rs, ss, ps, rt, qs, l, nb, k) : {Nb.Slots.module(nb, rt, qs, l) == M.Mod.bytes(_) : List<&2, Word(8n)>}
  %module.is(rt, qs, l, nb) : {_ == m : List<&2, Word(8n)>}
  %Equal.sym(Nat, Nat.sub(Lk.Obj.count(rt), 4n), x, count(Gs(rs, ss), rt, er)) : {Md.Module.bytes(t, j, Nb.Slots.types(nb), _, 1n+_, z, Nb.Slots.code(nb, rt, qs, l, sn)) == m : List<&2, Word(8n)>}
  %et : {Md.Module.bytes(_, j, Nb.Slots.types(nb), x, 1n+x, z, Nb.Slots.code(nb, rt, qs, l, sn)) == m : List<&2, Word(8n)>}
  %Equal.sym(Bs(), Nb.Slots.types(nb), It.Nums.bytes(F.Fns.types(fs), Nil{}), Lb.types(nb, hs, rt, qs, l, a)) : {Md.Module.bytes(1n+k, j, _, x, 1n+x, z, Nb.Slots.code(nb, rt, qs, l, sn)) == m : List<&2, Word(8n)>}
  %Equal.sym(Bs(), Nb.Slots.code(nb, rt, qs, l, sn), F.Fns.bytes(fs, sn), Lb.code(nb, hs, rt, qs, l, sn, a)) : {Md.Module.bytes(1n+k, j, It.Nums.bytes(F.Fns.types(fs), Nil{}), x, 1n+x, z, _) == m : List<&2, Word(8n)>}
  byte.list(Md.Module.bytes(1n+k, j, It.Nums.bytes(F.Fns.types(fs), Nil{}), x, 1n+x, z, F.Fns.bytes(fs, sn)), m, Mp.bytes(k, fs, x, 1n+x, ns, j, z, Equal.sym(Nat, List.length(&2, F.Fn, fs), j, Equal.trans(Nat, List.length(&2, F.Fn, fs), List.length(&2, Sl.Slot, ts), j, Fn.fns.len(ts, n), La.of.len(nb, hs))), Lb.size(nb, hs, rt, qs, l, a)))

# The module of a source
# ----------------------

def module.if(b: Bool, +l: Lk.Linked, +w: List<&2, Word(8n)>, e: {Lk.Linked.fits(l) == b : Bool}, h: {Lk.Linked.module.if(b, l) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}):
  match b:
    case True{}:
      (e, K.some.inj(List<&2, Word(8n)>, Lk.Linked.bytes(l), w, h))
    case False{}:
      K.none.some(List<&2, Word(8n)>, K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}), w, h)

# a linked program with a module fits
def module.fits(+l: Lk.Linked, +w: List<&2, Word(8n)>, h: {Lk.Linked.module(l) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}):
  module.if(Lk.Linked.fits(l), l, w, {==}, h)

# the largest type is that of run or more
def top.one(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l)) ->
  {Nat.is_le(1n, U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}:
  Lb.type.le(nb, Nat.add(List.length(&2, Nt.Fun, Gs(rs, ss)), 1n), 0, Sl.Slot.run{}, Fd.All(rs, ss, ps), rt, qs, l, a, Lg.export(rs, ss, ps, Nu.Nums{rt, qs, l}, nb, g, 1n, Sl.Slot.run{}, {==}))

# with any names for the parts of a linked program
def of.all(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb),
  +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), m: Small(nb, l),
  +er: {rt == Hm.Obj(Hm.Funs(Gs(rs, ss), Hm.Exports())) : Ob.Obj}, +ew: {w == Nb.Slots.module(nb, rt, qs, l) : List<&2, Word(8n)>}, +lb: Wo.Labs(All(rs, ss, ps), Nu.Nums{rt, qs, l}), +ef: {All(rs, ss, ps) == So.Funs(Rup.Source{rs, ss, ps}) : Funs()}) -> So.Of(Rup.Source{rs, ss, ps}, w):
  +t = U32.to_nat(Nb.Slots.top(nb, 0))
  +k = Nat.sub(t, 1n)
  +et = {K.le.sub(1n, t, top.one(rs, ss, ps, rt, qs, l, nb, g, a)) : {1n+k == t : Nat}}
  (Mod(rs, ss, ps, rt, qs, l, nb, k),
    ((%ef : Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), _); good(rs, ss, ps, rt, qs, l, nb, k, dp, g, o, v, a, et, m)),
     ((%ef : Wo.Labs(_, Nu.Nums{rt, qs, l}); lb),
      list.byte(w, M.Mod.bytes(Sl.Linked.mod(Mod(rs, ss, ps, rt, qs, l, nb, k))), Equal.trans(List<&2, Word(8n)>, w, Nb.Slots.module(nb, rt, qs, l), M.Mod.bytes(Sl.Linked.mod(Mod(rs, ss, ps, rt, qs, l, nb, k))), ew, bytes(rs, ss, ps, rt, qs, l, nb, k, er, a, et))))))

# rt, qs and nb are those of the source and of l
def of.linked(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +l: Lk.Linked, +el: {l == Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) : Lk.Linked},
  +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, q: K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>})) ->
  So.Of(Rup.Source{rs, ss, ps}, w):
  (+fits, +ew) = q
  +rt = Lk.Runtime.with(Ob.Obj.of(rs), ss)
  +qs = Ls.Parts.objs(ps)
  +nb = Nb.Linked.slots(l)
  +hs = Fd.All(rs, ss, ps)
  +new = Fd.new(ps, Gs(rs, ss), rt, o)
  +eh = Fd.objs(rs, ss, ps)
  +g = {(eh, ({==}, (el, (new, fits)))) : La.Given(hs, Nu.Nums{rt, qs, l}, nb)}
  of.all(rs, ss, ps, rt, qs, l, nb, dp, w, g, o, v, Lb.all(nb, hs, rt, qs, l, eh, known(rt, qs, l, nb, el, {==}, new, fits)), small(rt, qs, l, nb, el, {==}, new, fits), Hm.obj.rt(rs, ss),
    Equal.trans(List<&2, Word(8n)>, w, Lk.Linked.bytes(l), Nb.Slots.module(nb, rt, qs, l), Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(l), w, ew), module(rt, qs, l, nb, el, {==}, new, fits)), Lx.labels(rs, ss, ps, l, new), {==})

# Bend does not unfold two linked programs when their fields are compared one by one
def Same(c: Lk.Linked, d: Lk.Linked) -> Data:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      K.P2({a1 == b1 : Ob.Obj}, K.P2({a2 == b2 : Shm.Homes<Lk.Member>}, K.P2({a3 == b3 : Slb.Labels}, K.P2({a4 == b4 : Nat}, {a5 == b5 : Lk.Pages}))))

def same.eq(c: Lk.Linked, d: Lk.Linked, h: Same(c, d)) -> {c == d : Lk.Linked}:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      (e1, h1) = h
      (e2, h2) = h1
      (e3, h3) = h2
      (e4, e5) = h3
      %e1 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{_, b2, b3, b4, b5} : Lk.Linked}
      %e2 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, _, b3, b4, b5} : Lk.Linked}
      %e3 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, _, b4, b5} : Lk.Linked}
      %e4 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, a3, _, b5} : Lk.Linked}
      %e5 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, a3, a4, _} : Lk.Linked}
      {==}

def source.linked(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>) -> {Ls.Source.linked(Rup.Source{rs, ss, ps}) == Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) : Lk.Linked}:
  same.eq(Ls.Source.linked(Rup.Source{rs, ss, ps}), Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), ({==}, ({==}, ({==}, ({==}, {==})))))

def source.module(+c: Rup.Source) -> {Lk.Linked.module(Ls.Source.linked(c)) == Ls.Source.module(c) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def named(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +dp: List<&2, Nat>, h: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), Rup.Source{rs, ss, ps}), dp) == True{} : Bool}) -> {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}:
  +fs = All(rs, ss, ps)
  +b1 = Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))
  +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  +b4 = Nt.Fun.all_valid(fs, fs, dp)
  +h1 = {h : {(b1 && b2 && b3 && b4) == True{} : Bool}}
  K.and.l(b1, b2, K.and.l(b1 && b2, b3, K.and.l(b1 && b2 && b3, b4, h1)))

def of.source(c: Rup.Source, +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), dp) == True{} : Bool}, made: {Lk.Linked.module(Ls.Source.linked(c)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  match c:
    case Rup.Source{+rs, +ss, +ps}:
      of.linked(rs, ss, ps, dp, w, Ls.Source.linked(Rup.Source{rs, ss, ps}), source.linked(rs, ss, ps), named(rs, ss, ps, dp, valid),
        K.p2.fst({Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, K.P2({Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.alloc()}, 1n) == True{} : Bool}, {Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.run()}, 2n) == True{} : Bool}), So.valid(Rup.Source{rs, ss, ps}, dp, valid)),
        module.fits(Ls.Source.linked(Rup.Source{rs, ss, ps}), w, made))

# FACT: what the laws of ../spec.bend need of the linker
def of(+c: Rup.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  of.source(c, ds, w, valid, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(Ls.Source.linked(c)), Ls.Source.module(c), source.module(c)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; made))
