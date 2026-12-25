# Link: the module of a source is that of a linked program
# ========================================================
#
# From the laws of ../numbers.bend. Mod: the program that the linker makes of a source, as the
# proofs see it (slots.bend). good: it is one of the functions of the source; laid: its ELF64
# binary is the one that the linker writes, within the ELF loader bounds.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/sums.bend as Su
import ../../shared/wasm/divide.bend as Dv
import ../../shared/x86/elf_num.bend as EN
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./fits.bend as Fi
import ./valid.bend as Va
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
  K.P2({N.fits(27n, List.length(&2, Nb.Slot, nb)) == True{} : Bool},
    K.P2({N.fits(32n, Nat.div(Nat.add(2048n, Nb.Slots.size(nb)), 128n)) == True{} : Bool},
      K.P2({N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), Names(nb, l)))) == True{} : Bool},
           {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool})))

def small.of(+nb: La.Ns(), +l: Lk.Linked,
  h: {N.fits(27n, List.length(&2, Nb.Slot, nb)) == True{} : Bool} &
     {N.fits(32n, Nat.div(Nat.add(2048n, Nb.Slots.size(nb)), 128n)) == True{} : Bool} &
     {N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))))) == True{} : Bool} &
     {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}) -> Small(nb, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def fits.at(+l: Lk.Linked, +m: Lk.Linked, e: {l == m : Lk.Linked}, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.fits(m) == True{} : Bool}:
  %e : {Lk.Linked.fits(_) == True{} : Bool}
  h

def small(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Small(nb, l):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Small(_, l)
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Small(Nb.Linked.slots(_), _)
  small.of(Nb.Linked.slots(Nb.Parts.linked(rt, ps)), Nb.Parts.linked(rt, ps), Nb.a_module_that_fits_is_small(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits)))

def module(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  {Lk.Linked.bytes(l) == Nb.Slots.module(nb, rt, ps, l) : List<&2, Word(8n)>}:
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : {Lk.Linked.bytes(l) == Nb.Slots.module(_, rt, ps, l) : List<&2, Word(8n)>}
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : {Lk.Linked.bytes(_) == Nb.Slots.module(Nb.Linked.slots(_), rt, ps, _) : List<&2, Word(8n)>}
  Nb.the_module_is_its_functions(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

def known(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Kn.Slots.known(nb, Con{Nb.Part{Nt.Home.rt{}, rt}, ps}):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Kn.Slots.known(_, Con{Nb.Part{Nt.Home.rt{}, rt}, ps})
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Kn.Slots.known(Nb.Linked.slots(_), Con{Nb.Part{Nt.Home.rt{}, rt}, ps})
  Kn.slots.known(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

# ELF64 size bounds
# -----------------

def fits.of_to(+k: Nat, +w: Word(k)) -> {N.fits(k, N.to(k, w)) == True{} : Bool}:
  N.eq.fits(k, N.to(k, w), Equal.cong(Word(k), Nat, z => N.to(k, z), N.from(k, N.to(k, w)), w, Q.inc.to(k, w)))

def times2.seven(q: Nat) -> {Q.times2(7n, q) == Nat.mul(q, 128n) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Q.times2(7n, 1n+p), Nat.add(128n, Q.times2(7n, p)), Nat.add(128n, Nat.mul(p, 128n)),
        EN.times2.succ(7n, p),
        Equal.cong(Nat, Nat, z => Nat.add(128n, z), Q.times2(7n, p), Nat.mul(p, 128n), times2.seven(p)))

def div128.fits39.go(+x: Nat, +q: Nat, +r: Nat, hq: {N.fits(32n, q) == True{} : Bool}, dm: Dv.Is(x, q, 127n, r)) ->
  {N.fits(39n, x) == True{} : Bool}:
  (ex, hr) = dm
  +hfr = N.fits.le(7n, r, 127n, hr, {==})
  +w = W.cat(7n, 32n, N.from(7n, r), N.from(32n, q))
  +et1 = EN.to_nat.cat(7n, 32n, N.from(7n, r), N.from(32n, q))
  +et2 = {(%Equal.sym(Nat, N.to(7n, N.from(7n, r)), r, N.fits.eq(7n, r, hfr)) :
      {Nat.add(_, Q.times2(7n, N.to(32n, N.from(32n, q)))) == Nat.add(r, Nat.mul(q, 128n)) : Nat};
    %Equal.sym(Nat, N.to(32n, N.from(32n, q)), q, N.fits.eq(32n, q, hq)) :
      {Nat.add(r, Q.times2(7n, _)) == Nat.add(r, Nat.mul(q, 128n)) : Nat};
    Equal.cong(Nat, Nat, z => Nat.add(r, z), Q.times2(7n, q), Nat.mul(q, 128n), times2.seven(q))) :
    {Nat.add(N.to(7n, N.from(7n, r)), Q.times2(7n, N.to(32n, N.from(32n, q)))) == Nat.add(r, Nat.mul(q, 128n)) : Nat}}
  +ew = Equal.trans(Nat, N.to(39n, w), Nat.add(r, Nat.mul(q, 128n)), x,
    Equal.trans(Nat, N.to(39n, w), Nat.add(N.to(7n, N.from(7n, r)), Q.times2(7n, N.to(32n, N.from(32n, q)))), Nat.add(r, Nat.mul(q, 128n)), et1, et2),
    Equal.trans(Nat, Nat.add(r, Nat.mul(q, 128n)), Nat.add(Nat.mul(q, 128n), r), x, K.add.comm(r, Nat.mul(q, 128n)), Equal.sym(Nat, x, Nat.add(Nat.mul(q, 128n), r), ex)))
  %ew : {N.fits(39n, _) == True{} : Bool}
  fits.of_to(39n, w)

def div128.fits39(+x: Nat, hq: {N.fits(32n, Nat.div(x, 128n)) == True{} : Bool}) -> {N.fits(39n, x) == True{} : Bool}:
  div128.fits39.go(x, Nat.div(x, 128n), Nat.mod(x, 128n), hq, Dv.divmod.is(x, 127n))

def sum.fits64(+a: Nat, +b: Nat, ha: {N.fits(39n, a) == True{} : Bool}, hb: {N.fits(32n, b) == True{} : Bool}) ->
  {N.fits(64n, Nat.add(a, b)) == True{} : Bool}:
  N.fits.more(40n, 24n, Nat.add(a, b), Su.fits.sum(a, b, 39n, ha, N.fits.more(32n, 7n, b, hb)))

def names.len(+ns: Bs()) -> {List.length(&2, Word(8n), Md.Names.section(ns)) == Nat.add(5n, List.length(&2, Word(8n), ns)) : Nat}:
  {==}

def names.fits32(+ns: Bs(), h: {N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), ns))) == True{} : Bool}) ->
  {N.fits(32n, List.length(&2, Word(8n), Md.Names.section(ns))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Word(8n), Md.Names.section(ns)), Nat.add(5n, List.length(&2, Word(8n), ns)), names.len(ns)) : {N.fits(32n, _) == True{} : Bool}
  N.fits.le(32n, Nat.add(5n, List.length(&2, Word(8n), ns)), Nat.add(11n, List.length(&2, Word(8n), ns)),
    EN.le.mono.l(5n, 11n, List.length(&2, Word(8n), ns), {==}), h)

# How many words a function takes
# -------------------------------

# each function of ds takes fewer than k words; 1 + k: the largest type
def below(ds: Funs(), +fs: Funs(), +dp: List<&2, Nat>, +nb: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +k: Nat, +a: Lb.All(nb, hs, rt, ps, l), +htop: {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}, +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat},
  p: Sl.Placed(ds, La.Slots.of(nb, hs), Nu.Nums{rt, ps, l}), +v: {Nt.Fun.all_valid(ds, fs, dp) == True{} : Bool}) -> {Fi.Below(ds, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +rest}:
      (e, more) = p
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +b1 = Nat.is_lt(m, Nt.Fun.limit())
      +b2 = Nt.Ins.is_valid(c, m, fs, dp, Nt.Fn.depth(f, dp))
      +b3 = Nt.Fun.all_valid(rest, fs, dp)
      +hm = {K.lt.weak(m, Nt.Fun.limit(), K.and.l(b1, b2, K.and.l(b1 && b2, b3, v))) : {Nat.is_le(m, Nt.Fun.limit()) == True{} : Bool}}
      +q = {Lb.type.le(nb, Sl.Num(n, f), 0, Sl.Slot.fun{Nt.Fun{f, m, c}}, hs, rt, ps, l, a, htop, e) : {Nat.is_le(U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}}
      +w = {Equal.trans(Nat, U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(U32.from_nat(2n+m)), 2n+m,
        Equal.cong(U32, Nat, x => U32.to_nat(x), Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), U32.from_nat(2n+m), Equal.trans(U32, Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), Em.Type.words(m), U32.from_nat(2n+m), Va.put.type(f, m, c), Fi.type.nat(m))),
        I.to.from(2n+m, N.fits.le(32n, 2n+m, 2n+Nt.Fun.limit(), hm, Va.limit.fits()))) : {U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))) == 2n+m : Nat}}
      K.and.i(Nat.is_lt(m, k), Fi.Below(rest, k),
        K.le.lt(m, k, (%Equal.sym(Nat, 1n+k, U32.to_nat(Nb.Slots.top(nb, 0)), et) : {Nat.is_le(2n+m, _) == True{} : Bool}; %w : {Nat.is_le(_, U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}; q : {Nat.is_le(2n+m, 1n+k) == True{} : Bool})),
        below(rest, fs, dp, nb, hs, rt, ps, l, k, a, htop, et, more, K.and.r(b1 && b2, b3, v)))

# A good program
# --------------

def made(-hs: La.Hs(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, -nb: La.Ns(), g: La.Given(hs, Nu.Nums{rt, qs, l}, nb)) -> Nu.Made(Nu.Nums{rt, qs, l}):
  (_, g1) = g
  (_, m) = g1
  m

# FACT
def good.go(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +dp: List<&2, Nat>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool},
  +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat},
  +m1: {N.fits(27n, List.length(&2, Nb.Slot, nb)) == True{} : Bool},
  +m3: {N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), Names(nb, l)))) == True{} : Bool},
  +m4: {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}) -> Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), All(rs, ss, ps)):
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +hs = Fd.All(rs, ss, ps)
  +x = List.length(&2, Nt.Fun, Gs(rs, ss))
  +p = {Lg.placed(rs, ss, ps, n, nb, g, o) : Sl.Placed(All(rs, ss, ps), La.Slots.of(nb, hs), n)}
  (made(hs, rt, qs, l, nb, g), (p, (Lg.from(nb, rs, ss, ps),
    ((%K.add.zero(x) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 0n, Sl.Slot.alloc{}, {==})),
    ((%Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x, K.add.succ(x, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(x, 0n), x, K.add.zero(x))) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 1n, Sl.Slot.run{}, {==})),
    ((%Equal.sym(Nat, List.length(&2, Sl.Slot, La.Slots.of(nb, hs)), List.length(&2, Nb.Slot, nb), La.of.len(nb, hs)) : {N.fits(27n, _) == True{} : Bool}; m1),
    (below(All(rs, ss, ps), All(rs, ss, ps), dp, nb, hs, rt, qs, l, k, a, m4, et, p, v),
    (K.lt.weak(k, Nt.Fun.limit(), K.lt.pred(k, Nt.Fun.limit(), (%Equal.sym(Nat, 1n+k, U32.to_nat(Nb.Slots.top(nb, 0)), et) : {Nat.is_lt(_, Nt.Fun.limit()) == True{} : Bool}; Q.lt.nat(Nb.Slots.top(nb, 0), 32768, m4)))),
    (Lb.ps.ok(nb, 0, hs, rt, qs, l, a, m4), (m3,
    (%K.add.comm(x, 3n) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.load{}} : Maybe<&2, Sl.Slot>}; Lg.export(rs, ss, ps, n, nb, g, 3n, Sl.Slot.load{}, {==}))))))))))))

def good(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +dp: List<&2, Nat>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool},
  +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat}, m: Small(nb, l)) -> Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), All(rs, ss, ps)):
  (m1, r1) = m
  (_, r2) = r1
  (m3, m4) = r2
  good.go(rs, ss, ps, rt, qs, l, nb, k, dp, g, o, v, a, et, m1, m3, m4)

# Its ELF64 binary
# ----------------

def module.is(+rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns()) ->
  {Md.Module.code(List.length(&2, Nb.Slot, nb), Nb.Slots.size(nb), Nb.Slots.code(nb, rt, qs, l, Md.Names.section(Names(nb, l)))) == Nb.Slots.module(nb, rt, qs, l) : Bs()}:
  {==}

def module.code.eq(+n1: Nat, +n2: Nat, +s1: Nat, +s2: Nat, +c1: Bs(), +c2: Bs(),
  en: {n1 == n2 : Nat}, es: {s1 == s2 : Nat}, ec: {c1 == c2 : Bs()}) ->
  {Md.Module.code(n1, s1, c1) == Md.Module.code(n2, s2, c2) : Bs()}:
  %Equal.sym(Nat, n1, n2, en) : {Md.Module.code(_, s1, c1) == Md.Module.code(n2, s2, c2) : Bs()}
  %Equal.sym(Nat, s1, s2, es) : {Md.Module.code(n2, _, c1) == Md.Module.code(n2, s2, c2) : Bs()}
  %Equal.sym(Bs(), c1, c2, ec) : {Md.Module.code(n2, s2, _) == Md.Module.code(n2, s2, c2) : Bs()}
  {==}

def laid(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat, +w: Bs(),
  +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), m: Small(nb, l), +ew: {w == Nb.Slots.module(nb, rt, qs, l) : Bs()}) ->
  So.Laid(Mod(rs, ss, ps, rt, qs, l, nb, k), w):
  (_, r1) = m
  (m2, r2) = r1
  (m3, _) = r2
  +hs = Fd.All(rs, ss, ps)
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +ts = La.Slots.of(nb, hs)
  +ns = Names(nb, l)
  +sn = Md.Names.section(ns)
  +body = Lb.Slots.bytes(ts, n, Nil{})
  +sz = List.length(&2, Word(8n), body)
  +code = Lb.Slots.bytes(ts, n, sn)
  +esz = Lb.size(nb, hs, rt, qs, l, a)
  +ebytes = Equal.trans(Bs(), w, Nb.Slots.module(nb, rt, qs, l), Md.Module.code(List.length(&2, Sl.Slot, ts), sz, code), ew,
    Equal.trans(Bs(), Nb.Slots.module(nb, rt, qs, l), Md.Module.code(List.length(&2, Nb.Slot, nb), Nb.Slots.size(nb), Nb.Slots.code(nb, rt, qs, l, sn)),
      Md.Module.code(List.length(&2, Sl.Slot, ts), sz, code),
      Equal.sym(Bs(), Md.Module.code(List.length(&2, Nb.Slot, nb), Nb.Slots.size(nb), Nb.Slots.code(nb, rt, qs, l, sn)), Nb.Slots.module(nb, rt, qs, l), module.is(rt, qs, l, nb)),
      module.code.eq(List.length(&2, Nb.Slot, nb), List.length(&2, Sl.Slot, ts), Nb.Slots.size(nb), sz, Nb.Slots.code(nb, rt, qs, l, sn), code,
        Equal.sym(Nat, List.length(&2, Sl.Slot, ts), List.length(&2, Nb.Slot, nb), La.of.len(nb, hs)), esz, Lb.code(nb, hs, rt, qs, l, sn, a))))
  +hf39 = {(%esz : {N.fits(39n, Nat.add(2048n, _)) == True{} : Bool};
    div128.fits39(Nat.add(2048n, Nb.Slots.size(nb)), m2)) :
    {N.fits(39n, Nat.add(2048n, sz)) == True{} : Bool}}
  +elen = Equal.trans(Nat, List.length(&2, Word(8n), code), List.length(&2, Word(8n), K.app(Word(8n), body, sn)), Nat.add(sz, List.length(&2, Word(8n), sn)),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), code, K.app(Word(8n), body, sn), Lb.slots.bytes.app(ts, n, sn)),
    Lb.len.app(body, sn))
  +hc64 = {(%Equal.sym(Nat, List.length(&2, Word(8n), code), Nat.add(sz, List.length(&2, Word(8n), sn)), elen) :
      {N.fits(64n, Nat.add(2048n, _)) == True{} : Bool};
    %Equal.sym(Nat, Nat.add(Nat.add(2048n, sz), List.length(&2, Word(8n), sn)), Nat.add(2048n, Nat.add(sz, List.length(&2, Word(8n), sn))), K.add.assoc(2048n, sz, List.length(&2, Word(8n), sn))) :
      {N.fits(64n, _) == True{} : Bool};
    sum.fits64(Nat.add(2048n, sz), List.length(&2, Word(8n), sn), hf39, names.fits32(ns, m3))) :
    {N.fits(64n, Nat.add(2048n, List.length(&2, Word(8n), code))) == True{} : Bool}}
  (ebytes, (hf39, hc64))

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
def top.one(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb), +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +htop: {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}) ->
  {Nat.is_le(1n, U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}:
  Lb.type.le(nb, Nat.add(List.length(&2, Nt.Fun, Gs(rs, ss)), 1n), 0, Sl.Slot.run{}, Fd.All(rs, ss, ps), rt, qs, l, a, htop, Lg.export(rs, ss, ps, Nu.Nums{rt, qs, l}, nb, g, 1n, Sl.Slot.run{}, {==}))

# with any names for the parts of a linked program
def of.all(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +g: La.Given(Fd.All(rs, ss, ps), Nu.Nums{rt, qs, l}, nb),
  +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, +a: Lb.All(nb, Fd.All(rs, ss, ps), rt, qs, l), +m: Small(nb, l),
  +ew: {w == Nb.Slots.module(nb, rt, qs, l) : List<&2, Word(8n)>}, +lb: Wo.Labs(All(rs, ss, ps), Nu.Nums{rt, qs, l}), +ef: {All(rs, ss, ps) == So.Funs(Ls.Source{rs, ss, ps}) : Funs()}) -> So.Of(Ls.Source{rs, ss, ps}, w):
  (_, r1) = m
  (_, r2) = r1
  (_, +m4) = r2
  +t = U32.to_nat(Nb.Slots.top(nb, 0))
  +k = Nat.sub(t, 1n)
  +et = {K.le.sub(1n, t, top.one(rs, ss, ps, rt, qs, l, nb, g, a, m4)) : {1n+k == t : Nat}}
  (Mod(rs, ss, ps, rt, qs, l, nb, k),
    ((%ef : Sl.Good(Mod(rs, ss, ps, rt, qs, l, nb, k), _); good(rs, ss, ps, rt, qs, l, nb, k, dp, g, o, v, a, et, m)),
     ((%ef : Wo.Labs(_, Nu.Nums{rt, qs, l}); lb),
      laid(rs, ss, ps, rt, qs, l, nb, k, w, a, m, ew))))

# rt, qs and nb are those of the source and of l
def of.linked(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +l: Lk.Linked, +el: {l == Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) : Lk.Linked},
  +o: {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}, +v: {Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, q: K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>})) ->
  So.Of(Ls.Source{rs, ss, ps}, w):
  (+fits, +ew) = q
  +rt = Lk.Runtime.with(Ob.Obj.of(rs), ss)
  +qs = Ls.Parts.objs(ps)
  +nb = Nb.Linked.slots(l)
  +hs = Fd.All(rs, ss, ps)
  +new = Fd.new(ps, Gs(rs, ss), rt, o)
  +eh = Fd.objs(rs, ss, ps)
  +g = {(eh, ({==}, (el, (new, fits)))) : La.Given(hs, Nu.Nums{rt, qs, l}, nb)}
  of.all(rs, ss, ps, rt, qs, l, nb, dp, w, g, o, v, Lb.all(nb, hs, rt, qs, l, eh, Fd.non_empty.all(rs, ss, ps), known(rt, qs, l, nb, el, {==}, new, fits)), small(rt, qs, l, nb, el, {==}, new, fits),
    Equal.trans(List<&2, Word(8n)>, w, Lk.Linked.bytes(l), Nb.Slots.module(nb, rt, qs, l), Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(l), w, ew), module(rt, qs, l, nb, el, {==}, new, fits)), Lx.labels(rs, ss, ps, l, new), {==})

# Bend does not unfold two linked programs when their fields are compared one by one
def Same(c: Lk.Linked, d: Lk.Linked) -> Data:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      K.P2({a1 == b1 : Ob.Obj}, K.P2({a2 == b2 : Lk.Homes<Lk.Member>}, K.P2({a3 == b3 : Lk.Labels}, K.P2({a4 == b4 : Nat}, {a5 == b5 : Lk.Pages}))))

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

def source.linked(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>) -> {Ls.Source.linked(Ls.Source{rs, ss, ps}) == Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) : Lk.Linked}:
  same.eq(Ls.Source.linked(Ls.Source{rs, ss, ps}), Nb.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), ({==}, ({==}, ({==}, ({==}, {==})))))

def source.module(+c: Ls.Source) -> {Lk.Linked.module(Ls.Source.linked(c)) == Ls.Source.module(c) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def named(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +dp: List<&2, Nat>, h: {Nt.Program.is_valid(Ls.Source.program(Ls.Source{rs, ss, ps}), dp) == True{} : Bool}) -> {Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps)) == True{} : Bool}:
  +fs = All(rs, ss, ps)
  +b1 = Nt.Parts.are_named(Lg.Parts(Gs(rs, ss), ps))
  +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  +b4 = Nt.Fun.all_valid(fs, fs, dp)
  +h1 = {h : {(b1 && b2 && b3 && b4) == True{} : Bool}}
  K.and.l(b1, b2, K.and.l(b1 && b2, b3, K.and.l(b1 && b2 && b3, b4, h1)))

def of.source(c: Ls.Source, +dp: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: {Nt.Program.is_valid(Ls.Source.program(c), dp) == True{} : Bool}, made: {Lk.Linked.module(Ls.Source.linked(c)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  match c:
    case Ls.Source{+rs, +ss, +ps}:
      of.linked(rs, ss, ps, dp, w, Ls.Source.linked(Ls.Source{rs, ss, ps}), source.linked(rs, ss, ps), named(rs, ss, ps, dp, valid),
        K.p2.fst({Nt.Fun.all_valid(All(rs, ss, ps), All(rs, ss, ps), dp) == True{} : Bool}, K.P2({Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.alloc()}, 1n) == True{} : Bool}, {Nt.Fun.is_in(All(rs, ss, ps), Nt.Fn.rt{Rt.Rt.run()}, 2n) == True{} : Bool}), So.valid(Ls.Source{rs, ss, ps}, dp, valid)),
        module.fits(Ls.Source.linked(Ls.Source{rs, ss, ps}), w, made))

# FACT: what the laws of ../spec.bend need of the linker
def of(+c: Ls.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, +valid: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}, +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> So.Of(c, w):
  of.source(c, ds, w, valid, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(Ls.Source.linked(c)), Ls.Source.module(c), source.module(c)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; made))
