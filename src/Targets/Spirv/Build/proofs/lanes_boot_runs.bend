# What is known at each step of the start
# =======================================
#
# LAW known: a place that the steps of the start reach has what the turn needs there (Fit), and behind the last step the registers are those of ./lanes_boot.bend (Fine).
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Machine/group.bend as G
import ../../Code/impl.bend as Cd
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as Sl
import ../group.bend as Bg
import ../../../../Shared/proofs/order.bend as Ow
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_boot.bend as Lb
import ./lanes_boot_open.bend as Bo
import ./lanes_boot_puts.bend as Pu
import ./lanes_boot_steps.bend as Bs
import ./lanes_boots.bend as B
import ./lanes_state.bend as S
import ./lanes_x2.bend as X

# the two words of the register i
def Js(+i: Nat) -> List<&2, U32>:
  [Sl.At(i), U32.add(Sl.At(i), 1)]

def Far(+i: Nat, +j: U32) -> Data:
  S.Yes(Pu.Away(Js(i), j))

def Ends(ds: Bs.Dos()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

# what the write lo of the register i needs: the words of the machine stay, the word of the slices comes last, and So.Early.count stays (it is not about i; or the base is 0; or the base comes now, and the arrays and the bytes are there)
def Fit.reg(+i: Nat, +lo: U32, +ds: Bs.Dos(), s: Ln.State) -> Data:
  match s:
    case Ln.State{+q0, +q1, +q2, _, +rs}:
      Gc.And(Gc.And(Gc.Le(6n, i), Gc.And(Gc.And(Far(i, 0), Far(i, 1)), Gc.And(Far(i, 4), Far(i, 5)))), Gc.And(Gc.Alt(Far(i, G.Wait.wide()), Ends(ds)),
        Gc.Alt(Gc.And(Far(i, G.Reg.start()), Far(i, G.Reg.base())), Gc.Alt(Gc.And(Far(i, G.Reg.base()), Lb.Has(rs, 27n, Ln.Reg{27n, 0, 0})),
          Gc.And(Gc.And({i == 27n : Nat}, {lo == G.Start.bytes() : U32}), Gc.And(S.Yes(U32.is_le(1, q1)), S.Yes(U32.is_le(1, q2))))))))

# at a question the count of the collector is still 0 (the register of the watched frames is 0), or the base of the nursery is there and so are the arrays and the
# bytes (B.Count.zero of ./lanes_boots.bend): the answer must keep one of them
def Ready(s: Ln.State) -> Data:
  match s:
    case Ln.State{_, +q1, +q2, _, +rs}:
      Gc.Alt(Lb.Has(rs, 20n, Ln.Reg{20n, 0, 0}), Gc.And(Hp.Ex(U32, hi => Lb.Has(rs, 27n, Ln.Reg{27n, G.Start.bytes(), hi})), Gc.And(S.Yes(U32.is_le(1, q1)), S.Yes(U32.is_le(1, q2)))))

def Fit(d: Ln.Do, +ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State) -> Data:
  match d:
    case Ln.Do.ask{_, _}:
      Gc.And(Bs.Is.more(ds), Ready(s))
    case Ln.Do.less{+k, +on}:
      Gc.Alt({U32.is_lt(Ln.State.ans(s), k) == False{} : Bool}, Gc.Alt({on == True{} : Bool}, {Bs.Free(z) == False{} : Bool}))
    case Ln.Do.set{+i, +x}:
      Gc.And(Bt.Slot.free(Gr.U(Bs.Two(z)), i), Gc.And(Ln.Is.const(x), Fit.reg(i, Re.Lo(Bs.Nums(z), x), ds, s)))
    case Ln.Do.said{+i}:
      Gc.And(Bt.Slot.good(Gr.U(Bs.Two(z)), i), Fit.reg(i, Ln.State.ans(s), ds, s))

def Pages(+z: X.Fixed) -> U32:
  Bg.Slice.pages(U32.from_nat(Bs.Top(z)))

def Wides(+z: X.Fixed) -> U32:
  Bg.Slices.pages(U32.from_nat(Bs.Top(z)))

# The registers of the start are 8 to 28, and 17 and 19 hold the pages of the memory and of the arrays
def In(+i: Nat) -> Bool:
  Nat.is_le(8n, i) && Nat.is_le(i, 28n)

def Norm.one(+i: Nat, +lo: U32, +hi: U32, +q1: U32, +q2: U32) -> Ln.Reg:
  Bool.pick(Ln.Reg, In(i), Bool.pick(Ln.Reg, Nat.is_eq(i, 17n), Ln.Reg{i, q1, 0}, Bool.pick(Ln.Reg, Nat.is_eq(i, 19n), Ln.Reg{i, q2, 0}, Ln.Reg{i, lo, hi})), Ln.Reg{1n+i, lo, hi})

def Norm(rs: List<&2, Ln.Reg>, +q1: U32, +q2: U32) -> List<&2, Ln.Reg>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Ln.Reg{+i, +lo, +hi}, rest}:
      Con{Norm.one(i, lo, hi, q1, q2), Norm(rest, q1, q2)}

def Good(s: Ln.State) -> Data:
  match s:
    case Ln.State{_, +q1, +q2, _, +rs}:
      {Norm(rs, q1, q2) == rs : List<&2, Ln.Reg>}

def Know(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State) -> Data:
  match ds:
    case Nil{}:
      Gc.And(Lb.Fine(Bs.Nums(z), Pages(z), Wides(z), X.Fixed.most(z), s), Good(s))
    case Con{+d, +rest}:
      Gc.And(Fit(d, rest, z, s), Good(s))

def fit.of(+d: Ln.Do, +ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, k: Know(Con{d, ds}, z, s)) -> Fit(d, ds, z, s):
  (+f, _) = k
  f

# Know at each place from here on
def All(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State) -> Type:
  match ds:
    case Nil{}:
      Know(Nil{}, z, s)
    case Con{Ln.Do.ask{+b, +req}, +rest}:
      Know(Con{Ln.Do.ask{b, req}, rest}, z, s) & (@+x: Maybe<&2, Nat> -> B.Driver.gives(X.Fixed.driver(z), x) -> All(rest, z, Bs.Answered(z, b, req, s, x)))
    case Con{Ln.Do.less{+k, +on}, +rest}:
      Know(Con{Ln.Do.less{k, on}, rest}, z, s) & (({U32.is_lt(Ln.State.ans(s), k) == True{} : Bool} -> {on == True{} : Bool} -> Know(Nil{}, z, s)) & ({U32.is_lt(Ln.State.ans(s), k) == False{} : Bool} -> All(rest, z, s)))
    case Con{Ln.Do.set{+i, +x}, +rest}:
      Know(Con{Ln.Do.set{i, x}, rest}, z, s) & All(rest, z, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x)))
    case Con{Ln.Do.said{+i}, +rest}:
      Know(Con{Ln.Do.said{i}, rest}, z, s) & All(rest, z, Ln.State.put(s, i, Ln.State.ans(s), 0))

def halts(+ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, +xs: Ln.Grants(), +ds2: Bs.Dos(), +s2: Ln.State, h: Bs.Halts(ds, s, xs, ds2, s2), k: Know(ds, z, s)) -> Know(ds2, z, s2):
  (_, (a, b)) = h
  %Equal.sym(Bs.Dos(), ds2, ds, a) : Know(_, z, s2)
  %Equal.sym(Ln.State, s2, s, b) : Know(ds, z, _)
  k

def goes(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, +xs: Ln.Grants(), +ds2: Bs.Dos(), +s2: Ln.State, a: All(ds, z, s), h: Bs.Goes(ds, z, s, xs, ds2, s2)) -> Know(ds2, z, s2):
  match ds a h:
    case Nil{} k h:
      halts(Nil{}, z, s, xs, ds2, s2, h, k)
    case Con{Ln.Do.ask{+b, +req}, +rest} Tuple{k, _} Inl{h}:
      halts(Con{Ln.Do.ask{b, req}, rest}, z, s, xs, ds2, s2, h, k)
    case Con{Ln.Do.ask{+b, +req}, +rest} Tuple{_, f} Inr{Tuple{+x, Tuple{+us, Tuple{Tuple{_, d}, h}}}}:
      goes(rest, z, Bs.Answered(z, b, req, s, x), us, ds2, s2, f(x)(d), h)
    case Con{Ln.Do.less{+k, +on}, +rest} Tuple{w, _} Inl{h}:
      halts(Con{Ln.Do.less{k, on}, rest}, z, s, xs, ds2, s2, h, w)
    case Con{Ln.Do.less{+k, +on}, +rest} Tuple{_, Tuple{f, _}} Inr{Inl{Tuple{Tuple{e, o}, h}}}:
      halts(Nil{}, z, s, xs, ds2, s2, h, f(e)(o))
    case Con{Ln.Do.less{+k, +on}, +rest} Tuple{_, Tuple{_, f}} Inr{Inr{Tuple{e, h}}}:
      goes(rest, z, s, xs, ds2, s2, f(e), h)
    case Con{Ln.Do.set{+i, +x}, +rest} Tuple{k, _} Inl{h}:
      halts(Con{Ln.Do.set{i, x}, rest}, z, s, xs, ds2, s2, h, k)
    case Con{Ln.Do.set{+i, +x}, +rest} Tuple{_, a} Inr{h}:
      goes(rest, z, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x)), xs, ds2, s2, a, h)
    case Con{Ln.Do.said{+i}, +rest} Tuple{k, _} Inl{h}:
      halts(Con{Ln.Do.said{i}, rest}, z, s, xs, ds2, s2, h, k)
    case Con{Ln.Do.said{+i}, +rest} Tuple{_, a} Inr{h}:
      goes(rest, z, Ln.State.put(s, i, Ln.State.ans(s), 0), xs, ds2, s2, a, h)

# The steps
# ---------

# a driver that refuses nothing has the pages of the start
def Rich(+z: X.Fixed) -> Data:
  Gc.Alt({Bs.Free(z) == False{} : Bool}, Gc.And(Bo.Few(Pages(z)), Gc.Le(U32.to_nat(Lb.Pages()), U32.to_nat(X.Fixed.most(z)))))

def Got(+z: X.Fixed, +x: Maybe<&2, Nat>, +old: U32, +req: U32, +k: U32) -> Data:
  Gc.Alt({U32.is_lt(Sv.Spirv.grown(x, old, req, X.Fixed.most(z)), k) == False{} : Bool}, Gc.Alt({False{} == True{} : Bool}, {Bs.Free(z) == False{} : Bool}))

def got.some(x: Maybe<&2, Nat>, +z: X.Fixed, +old: U32, +req: U32, i: S.Yes(Maybe.is_some(&2, Nat, x)), +o: {U32.is_le(old, X.Fixed.most(z)) == True{} : Bool}, +t: Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(X.Fixed.most(z)))) -> Got(z, x, old, req, U32.add(old, req)):
  match x i:
    case Some{+k} _:
      Inl{Bt.grown.ok(k, old, req, X.Fixed.most(z), o, t)}
    case None{} g:
      K.ft(Got(z, None{}, old, req, U32.add(old, req)), Equal.sym(Bool, False{}, True{}, g))

def got.one(+z: X.Fixed, +x: Maybe<&2, Nat>, +old: U32, +req: U32, d: B.Driver.gives(X.Fixed.driver(z), x), r: Rich(z), +one: {U32.is_le(old, 1) == True{} : Bool}, +t: Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(Lb.Pages()))) -> Got(z, x, old, req, U32.add(old, req)):
  match d r:
    case Inl{e} _:
      Inr{Inr{e}}
    case Inr{_} Inl{e}:
      Inr{Inr{e}}
    case Inr{i} Inr{Tuple{_, +l}}:
      got.some(x, z, old, req, i, Bt.u32.le.of.nat(old, X.Fixed.most(z), K.le.trans(U32.to_nat(old), 1n, U32.to_nat(X.Fixed.most(z)), Q.le.nat(old, 1, one), K.le.trans(1n, U32.to_nat(Lb.Pages()), U32.to_nat(X.Fixed.most(z)), {==}, l))), K.le.trans(Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(Lb.Pages()), U32.to_nat(X.Fixed.most(z)), t, l))

def frames.at(+z: X.Fixed, +n: U32, +x: Maybe<&2, Nat>, +d: B.Driver.gives(X.Fixed.driver(z), x), +r: Rich(z), f: Bo.Few(n), e: {U32.is_lt(1, n) == True{} : Bool}) -> Got(z, x, 1, U32.sub(n, 1), n):
  match f:
    case Inl{+i}:
      K.ft(Got(z, x, 1, U32.sub(n, 1), n), Equal.sym(Bool, False{}, True{}, (%i : {U32.is_lt(1, _) == True{} : Bool}; e)))
    case Inr{+i}:
      %Equal.sym(U32, n, 2, i) : Got(z, x, 1, U32.sub(_, 1), _)
      got.one(z, x, 1, 1, d, r, {==}, {==})

def frames(+z: X.Fixed, +x: Maybe<&2, Nat>, +d: B.Driver.gives(X.Fixed.driver(z), x), +r: Rich(z), e: {U32.is_lt(1, Pages(z)) == True{} : Bool}) -> Got(z, x, 1, U32.sub(Pages(z), 1), Pages(z)):
  match r:
    case Inl{i}:
      Inr{Inr{i}}
    case Inr{Tuple{+f, +l}}:
      frames.at(z, Pages(z), x, d, Inr{(f, l)}, f, e)

def first.lo(nn: Re.Nums) -> {Re.Lo(nn, Cd.Wd.ref(Lb.First())) == G.Start.bytes() : U32}:
  match nn:
    case Re.Nums{_, _, _}:
      {==}

def no(+z: X.Fixed, +ds: Bs.Dos(), +s: Ln.State, e: {False{} == True{} : Bool}) -> Know(ds, z, s):
  K.ft(Know(ds, z, s), Equal.sym(Bool, False{}, True{}, e))

def kept.one(+n: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, h: Lb.Kept(n, most, q0, q1, q2)) -> S.Yes(U32.is_le(1, q1)):
  (_, (+h1, _)) = h
  Ow.le.trans(1, Lb.Pages(), q1, {==}, h1)

def kept.two(+n: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, h: Lb.Kept(n, most, q0, q1, q2)) -> S.Yes(U32.is_le(1, q2)):
  (_, (_, (+h2, _))) = h
  h2

def slices(+z: X.Fixed, +q0: U32, +q1: U32, +q2: U32, +a: U32, +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +h: Lb.Kept(Pages(z), X.Fixed.most(z), q0, q1, q2)) ->
  All(Lb.Slices(True{}, Pages(z), Wides(z), True{}), z, Lb.Known(Bs.Nums(z), q0, q1, q2, a)):
  +n = Pages(z)
  +all = Wides(z)
  +most = X.Fixed.most(z)
  +nn = Bs.Nums(z)
  (((Unit{}, Inr{((Re.Hi(nn, Cd.Wd.ref(Lb.First())), Equal.cong(U32, Maybe<&2, Ln.Reg>, y => Some{Ln.Reg{27n, y, Re.Hi(nn, Cd.Wd.ref(Lb.First()))}}, Re.Lo(nn, Cd.Wd.ref(Lb.First())), G.Start.bytes(), first.lo(nn))), (kept.one(n, most, q0, q1, q2, h), kept.two(n, most, q0, q1, q2, h)))}), {==}), +x => _ =>
    ((Inr{Inl{{==}}}, {==}), (_ => _ => (Lb.known.fine(nn, n, all, most, Sv.Spirv.grown(x, q0, U32.sub(all, n), most), q1, q2, Sv.Spirv.grown(x, q0, U32.sub(all, n), most), Lb.kept.more(n, most, q0, q1, q2, x, U32.sub(all, n), l, hm, h)), {==}),
      e => (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inr{Unit{}}, Inl{({==}, {==})})))), {==}), (Lb.known.wide(nn, n, all, most, Sv.Spirv.grown(x, q0, U32.sub(all, n), most), q1, q2, Sv.Spirv.grown(x, q0, U32.sub(all, n), most), Lb.kept.more(n, most, q0, q1, q2, x, U32.sub(all, n), l, hm, h), Oi.u32.lt_not_le(Sv.Spirv.grown(x, q0, U32.sub(all, n), most), all, e)), {==})))))

# the registers behind the count of the bytes
def words(+z: X.Fixed, +q0: U32, +q1: U32, +q2: U32, +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +h: Lb.Kept(Pages(z), X.Fixed.most(z), q0, q1, q2), +h1: S.Yes(U32.is_le(1, q1)), +h2: S.Yes(U32.is_le(1, q2))) ->
  All(Lb.Words(True{}, Pages(z), Wides(z), True{}), z, Ln.State{q0, q1, q2, q2, [Ln.Reg{19n, q2, 0}, Lb.Const(Bs.Nums(z), 18n, 1), Ln.Reg{17n, q1, 0}, Lb.Const(Bs.Nums(z), 16n, Lb.Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}):
  (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inr{Inl{({==}, {==})}})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inr{Inr{(({==}, first.lo(Bs.Nums(z))), (h1, h2))}})))), {==}), (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), slices(z, q0, q1, q2, q2, l, hm, h))))))))))))))

def bytes(+z: X.Fixed, +q0: U32, +q1: U32, +a: U32, +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +r: Rich(z), +h0: {U32.is_le(Pages(z), q0) == True{} : Bool}, +h1: {U32.is_le(Lb.Pages(), q1) == True{} : Bool}, +g1: {U32.is_le(q1, X.Fixed.most(z)) == True{} : Bool}) ->
  All(Lb.Bytes(True{}, Pages(z), Wides(z), True{}), z, Ln.State{q0, q1, 0, a, [Ln.Reg{17n, q1, 0}, Lb.Const(Bs.Nums(z), 16n, Lb.Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}):
  +most = X.Fixed.most(z)
  (((Unit{}, Inl{{==}}), {==}), +x => +d => ((got.one(z, x, 0, 1, d, r, {==}, {==}), {==}), (_ => o => no(z, Nil{}, Ln.State{q0, q1, Sv.Spirv.grown(x, 0, 1, most), Sv.Spirv.grown(x, 0, 1, most), [Ln.Reg{17n, q1, 0}, Lb.Const(Bs.Nums(z), 16n, Lb.Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}, o),
    +e => (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})}))), {==}), words(z, q0, q1, Sv.Spirv.grown(x, 0, 1, most), l, hm, (h0, (h1, (Oi.u32.lt_not_le(Sv.Spirv.grown(x, 0, 1, most), 1, e), (g1, Bt.grown.le.most(x, 0, 1, most, Lb.nothing(most)))))), Ow.le.trans(1, Lb.Pages(), q1, {==}, h1), Oi.u32.lt_not_le(Sv.Spirv.grown(x, 0, 1, most), 1, e)))))))

def cells(+z: X.Fixed, +q0: U32, +a: U32, +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +r: Rich(z), +h0: {U32.is_le(Pages(z), q0) == True{} : Bool}) ->
  All(Lb.Cells(True{}, Pages(z), Wides(z), True{}), z, Ln.State{q0, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}):
  +most = X.Fixed.most(z)
  (((Unit{}, Inl{{==}}), {==}), +x => +d => ((got.one(z, x, 0, Lb.Pages(), d, r, {==}, {==}), {==}), (_ => o => no(z, Nil{}, Ln.State{q0, Sv.Spirv.grown(x, 0, Lb.Pages(), most), 0, Sv.Spirv.grown(x, 0, Lb.Pages(), most), [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}, o),
    +e => (((({==}, ({==}, ({==}, {==}))), (Unit{}, (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})})))), {==}), (((({==}, ({==}, ({==}, {==}))), (({==}, (({==}, {==}), ({==}, {==}))), (Inl{{==}}, Inl{({==}, {==})}))), {==}), bytes(z, q0, Sv.Spirv.grown(x, 0, Lb.Pages(), most), Sv.Spirv.grown(x, 0, Lb.Pages(), most), l, hm, r, h0, Oi.u32.lt_not_le(Sv.Spirv.grown(x, 0, Lb.Pages(), most), Lb.Pages(), e), Bt.grown.le.most(x, 0, Lb.Pages(), most, Lb.nothing(most))))))))

def steps(b: Bool, +z: X.Fixed, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +r: Rich(z), +e: {U32.is_lt(1, Pages(z)) == b : Bool}) ->
  All(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(Pages(z), 1)}, Con{Ln.Do.less{Pages(z), False{}}, Lb.Cells(True{}, Pages(z), Wides(z), True{})}}, Lb.Cells(True{}, Pages(z), Wides(z), True{})), z, Bs.Start()):
  match b:
    case False{}:
      cells(z, 1, 0, {==}, hm, r, Oi.u32.lt_not_le(1, Pages(z), e))
    case True{}:
      +most = X.Fixed.most(z)
      +n = Pages(z)
      (((Unit{}, Inl{{==}}), {==}), +x => +d => ((frames(z, x, d, r, e), {==}), (_ => o => no(z, Nil{}, Ln.State{Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), 0, 0, Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}, o),
        +e1 => cells(z, Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), K.p2.snd({U32.is_le(1, Sv.Spirv.grown(x, 1, U32.sub(n, 1), most)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), 65536) == True{} : Bool}, Bt.grown.ge.lt(x, 1, U32.sub(n, 1), most, {==}, hm)), hm, r, Oi.u32.lt_not_le(Sv.Spirv.grown(x, 1, U32.sub(n, 1), most), n, e1)))))

# LAW
def known(+z: X.Fixed, +ds: Bs.Dos(), +s: Ln.State, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +r: Rich(z), h: Bs.Reached(z, ds, s)) -> Know(ds, z, s):
  (+xs, g) = h
  goes(Bs.Steps(z), z, Bs.Start(), xs, ds, s, steps(U32.is_lt(1, Pages(z)), z, hm, r, {==}), g)
