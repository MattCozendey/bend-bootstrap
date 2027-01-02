import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_stack.bend as Ss
import ./read_token.bend as Rt
import ./top_bytes.bend as By
import ./read_step.bend as Rp
import ./read_first.bend as Rf
import ./read_new.bend as Nw
import ./read_on.bend as Ro
import ../../../Shared/proofs/split.bend as Sz
import ./read_begin.bend as Re
import ../../../Shared/proofs/arith.bend as A1
import ./meaning.bend as Mea
import ../../../Shared/proofs/sums.bend as Sum
import ./terms.bend as Te

# A new book
# ==========

# The bodies of the known defs
# ----------------------------

def tokens.inc(r: R.Reader) -> R.Reader:
  Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), Kn.Reader.sums(r)))

def tokens.cmp(r: R.Reader) -> R.Reader:
  Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r)))

def tokens.wnat(r: R.Reader) -> R.Reader:
  Kn.Reader.tokens(Kn.Known.wnat(), Kn.Reader.tokens(Kn.Known.wzero(), Kn.Reader.nats(r)))

def tk_as(-X: Maybe<List<&2, Bk.Item>>, -Y: Maybe<List<&2, Bk.Item>>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, e: {X == Y : Maybe<List<&2, Bk.Item>>}, t: Rt.Tk<X, r, d, dn, kp>) -> Rt.Tk<Y, r, d, dn, kp>:
  %e : Rt.Tk<_, r, d, dn, kp>
  t

type Begun<-r: Kn.Start, -d: Nat, -dn: Nat> is Data:
  Begun.over{-r2: R.Reader, known: Kn.Known, o: Ov.Over<r2>, e: {r == Kn.Start{r2, known} : Kn.Start}}
  Begun.on{-r2: R.Reader, known: Kn.Known, o: Rt.On<Nil{}, r2, d, dn, Some{known}>, e: {r == Kn.Start{r2, known} : Kn.Start}}

def of_over(st: List<&2, U32>, +m: St.M, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32, +bad: Bool, -d: Nat, -dn: Nat, f: @+b: Bool -> Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, Bool.or(b, bad)}>) ->
  Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}), d, dn>:
  match st:
    case Nil{}:
      Begun.over{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, Te.Known.of2(), f(True{}), {==}}
    case Con{_, Nil{}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Nil{}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, Con{+x9, Con{+x10, Con{+x11, Con{+x12, Con{+x13, Nil{}}}}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Kn.Known{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1}, f(False{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}}}}}}}}:
      Begun.over{Da.Reader.st(m, n, order, count), Te.Known.of2(), f(True{}), {==}}

def of_thirteen(-r: R.Reader, -d: Nat, -dn: Nat, h: Rt.On<Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}, r, d, dn, None{}>) -> Begun<Kn.Start.of(r), d, dn>:
  match h:
    case Rt.On{N, ds, w, +m, +n, l, st, +order, +count, e, en, Ss.Top{+x1, +r1, e1, Ss.Tm{p1, _}, Ss.Top{+x2, +r2, e2, Ss.Tm{p2, _}, Ss.Top{+x3, +r3, e3, Ss.Tm{p3, _}, Ss.Top{+x4, +r4, e4, Ss.Tm{p4, _}, Ss.Top{+x5, +r5, e5, Ss.Tm{p5, _}, Ss.Top{+x6, +r6, e6, Ss.Tm{p6, _}, Ss.Top{+x7, +r7, e7, Ss.Tm{p7, _}, Ss.Top{+x8, +r8, e8, Ss.Tm{p8, _}, Ss.Top{+x9, +r9, e9, Ss.Tm{p9, _}, Ss.Top{+x10, +r10, e10, Ss.Tm{p10, _}, Ss.Top{+x11, +r11, e11, Ss.Tm{p11, _}, Ss.Top{+x12, +r12, e12, Ss.Tm{p12, _}, Ss.Top{+x13, +r13, e13, Ss.Tm{p13, _}, Ar.Both{e14, ed}}}}}}}}}}}}}}}:
      -t1 = Ar.arr(U32, order)
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, t1, count, False{}}, e) : Begun<Kn.Start.of(_), d, dn>
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), _, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, _}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, _}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r3, Con{x4, r4}, e4) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, _}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r4, Con{x5, r5}, e5) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, _}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r5, Con{x6, r6}, e6) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, _}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r6, Con{x7, r7}, e7) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, _}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r7, Con{x8, r8}, e8) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, _}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r8, Con{x9, r9}, e9) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, _}}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r9, Con{x10, r10}, e10) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, _}}}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r10, Con{x11, r11}, e11) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, _}}}}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r11, Con{x12, r12}, e12) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, _}}}}}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r12, Con{x13, r13}, e13) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, _}}}}}}}}}}}}, t1, count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r13, Nil{}, e14) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, _}}}}}}}}}}}}}, t1, count, False{}}), d, dn>
      +known : Kn.Known = Kn.Known{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1}
      Begun.on{R.Reader{St.st(m), Da.na(n), Nil{}, t1, count, False{}}, known,
        Rt.On{N, ds, w, m, n, l, Nil{}, order, count, {==}, {\{Rt.Env: ok => tb => fd => pl => ec => fl => fi => sd => _ => Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, Rr.KnownOk{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, {==}, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1}}; \{}} : @en2: Rt.Env<N, ds, w, m, n, l, count, d, dn, None{}> -> Rt.Env<N, ds, w, m, n, l, count, d, dn, Some{known}>}(en), Ar.Both{{==}, ed}}, {==}}

def is_some(x: Maybe<List<&2, Bk.Item>>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def start_of(-r: R.Reader, -d: Nat, -dn: Nat, t: Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, r, d, dn, None{}>) -> Begun<Kn.Start.of(r), d, dn>:
  match t:
    case Rt.Tk.lost{e}:
      Empty.absurd(Begun<Kn.Start.of(r), d, dn>, (%e : is_some(_); Unit{}))
    case Rt.Tk.over{o}:
      match o:
        case Ov.Over.bad{+m, +n, st, +order, +count, e2}:
          %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e2) : Begun<Kn.Start.of(_), d, dn>
          of_over(st, m, n, order, count, True{}, d, dn, b => Sz.bool(b, b2 => Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, Bool.or(b2, True{})}>, Ov.Over.bad{m, n, Nil{}, order, count, {==}}, Ov.Over.bad{m, n, Nil{}, order, count, {==}}))
        case Ov.Over.out{+m, +n, st, +order, +count, +bad, +o2, e2}:
          %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e2) : Begun<Kn.Start.of(_), d, dn>
          of_over(st, m, n, order, count, bad, d, dn, b => Ov.Over.out{m, n, Nil{}, order, count, Bool.or(b, bad), o2, {==}})
    case Rt.Tk.on{its, e, h}:
      of_thirteen(r, d, dn, (%Equal.sym(Maybe<List<&2, Bk.Item>>, Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, Some{its}, e) : Rt.On<{\{None: Nil{}; \{Some: its2 => its2; \{}}} : @x2: Maybe<List<&2, Bk.Item>> -> List<&2, Bk.Item>}(_), r, d, dn, None{}>; h))

# The state before the first token
# --------------------------------

def five(names: Nat, h: K.Yes(Nat.is_le(26n, P.Pow(names)))) -> K.Yes(Nat.is_le(5n, names)):
  match names:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n+p:
      K.le.of_zero(p)

def first_on(-r: S.St & U32, +rows: Nat, +names: Nat, +n: Da.NM, +l: Se.Lts, tb: Rn.Tb<n, l, Con{Nil{}, Kt.Kt.names()}, names>, b: Rr.Begun<rows, names, r>) -> Rt.Tk<Some{Nil{}}, C.Reader.new(r, Da.na(n), names), rows, names, None{}>:
  match b:
    case Rr.Begun{_, +m, t, e, _, St.May.dead{el}, _, _}:
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(_, Da.na(n), names), rows, names, None{}>
      %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Re.new_is(U32, names, 0)) : Rt.Tk<Some{Nil{}}, R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}, rows, names, None{}>
      Rt.Tk.over{Ov.Over.out{m, n, Nil{}, Ar.Fill(U32, names, 0), 0, False{}, Ov.Out.steps{el}, {==}}}
    case Rr.Begun{w, +m, t, e, ok, St.May.yes{fi}, pl, fd}:
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(_, Da.na(n), names), rows, names, None{}>
      %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Re.new_is(U32, names, 0)) : Rt.Tk<Some{Nil{}}, R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}, rows, names, None{}>
      Rt.Tk.on{Nil{}, {==}, Rt.On{Rr.N0(), Nil{}, w, m, n, l, Nil{}, Ar.Fill(U32, names, 0), 0, {==}, Rt.Env{ok, tb, fd, pl, {==}, {==}, fi, {==}, Unit{}}, Ar.Both{{==}, {==}}}}

def core_of(-s: Kn.Start, +rows: Nat, +names: Nat, b: Begun<s, rows, names>) -> Ro.Read<Nil{}, C.Core.start(s, U32.shln(1, rows), rows)>:
  match b:
    case Begun.over{r2, +known, o, e}:
      +us = Ar.Fill(U32, C.Places.near(rows, 18n), 0)
      %Equal.sym(Kn.Start, s, Kn.Start{r2, known}, e) : Ro.Read<Nil{}, C.Core.start(_, U32.shln(1, rows), rows)>
      %Equal.sym(Array<U32>, Array.new(U32, C.Places.near(rows, 18n), 0), Ar.arr(U32, us), Re.new_is(U32, C.Places.near(rows, 18n), 0)) : Ro.Read<Nil{}, C.Core{r2, _, U32.shln(1, rows), known, False{}, 0, 0, 0}>
      Ro.Read.shut{Sh.shut_of(r2, us, U32.shln(1, rows), known, o)}
    case Begun.on{r2, +known, o, e}:
      +us = Ar.Fill(U32, C.Places.near(rows, 18n), 0)
      %Equal.sym(Kn.Start, s, Kn.Start{r2, known}, e) : Ro.Read<Nil{}, C.Core.start(_, U32.shln(1, rows), rows)>
      %Equal.sym(Array<U32>, Array.new(U32, C.Places.near(rows, 18n), 0), Ar.arr(U32, us), Re.new_is(U32, C.Places.near(rows, 18n), 0)) : Ro.Read<Nil{}, C.Core{r2, _, U32.shln(1, rows), known, False{}, 0, 0, 0}>
      Ro.Read.on{Ro.Reading{Nil{}, {==}, {==}, Nil{}, {==}, rows, names, r2, known, us, U32.shln(1, rows), o, Re.shln_pow(rows), P.Uses{C.Places.near(rows, 18n), K.le.trans(C.Places.near(rows, 18n), 18n, 24n, A1.min.r(rows, 18n), {==}), Re.fill_full(U32, C.Places.near(rows, 18n), 0)}, {==}}}

def start_new(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Nil{}}, r, d, dn, None{}>) -> Begun<Kn.Start.new(r), d, dn>:
  +t19 = Kn.Known.double()
  -t18 = Kn.Reader.tokens(Kn.Known.nat(), Kn.Reader.sums(r))
  -t17 = Kn.Reader.tokens(Kn.Known.wzero(), Kn.Reader.nats(r))
  -t16: Bk.Item = Bk.Item.term{Kt.Kt.divgo()}
  -t15 = Kn.Reader.tokens(Kn.Known.sub(), tokens.cmp(r))
  -t14 = Kn.Reader.tokens(Kn.Known.word(), tokens.inc(r))
  -t13 = Kn.Reader.tokens(Kn.Known.add(), r)
  -t12: Bk.Item = Bk.Item.term{Kt.Kt.wnat()}
  -t11 = Kn.Reader.tokens(Kn.Known.go(), tokens.wnat(r))
  -t10: Bk.Item = Bk.Item.term{Kt.Kt.wzero()}
  -t9: Bk.Item = Bk.Item.term{Kt.Kt.u32(0n)}
  -t8: Bk.Item = Bk.Item.term{Kt.Kt.step()}
  -t7: Bk.Item = Bk.Item.term{Kt.Kt.inc()}
  -t6: Bk.Item = Bk.Item.term{Kt.Kt.nat()}
  -t5: Bk.Item = Bk.Item.term{Kt.Kt.mul()}
  -t4: Bk.Item = Bk.Item.term{Kt.Kt.sub()}
  -t3: Bk.Item = Bk.Item.term{Kt.Kt.cmp()}
  -t2: Bk.Item = Bk.Item.term{Kt.Kt.add()}
  -t1: Bk.Item = Bk.Item.term{Kt.Kt.double()}
  start_of(Kn.Reader.tokens(Kn.Known.dm(), t11), d, dn,
    tk_as(By.Items(Rp.TokBytes(Kn.Known.dm()), Some{Con{t16, Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{t16, Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.dm(), t11), d, dn, None{}, {==}, Rp.tokens(Kn.Known.dm(), Some{Con{t16, Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}}, t11, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.go()), Some{Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}), Some{Con{t16, Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}}, t11, d, dn, None{}, {==}, Rp.tokens(Kn.Known.go(), Some{Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}, tokens.wnat(r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.wnat()), Some{Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}), Some{Con{t12, Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}}, tokens.wnat(r), d, dn, None{}, {==}, Rp.tokens(Kn.Known.wnat(), Some{Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}, t17, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.wzero()), Some{Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}), Some{Con{t10, Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}}, t17, d, dn, None{}, {==}, Rp.tokens(Kn.Known.wzero(), Some{Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}, Kn.Reader.nats(r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.zero()), Some{Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}), Some{Con{t9, Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.zero(), t14), d, dn, None{}, {==}, Rp.tokens(Kn.Known.zero(), Some{Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}, t14, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.word()), Some{Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}), Some{Con{t8, Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}}, t14, d, dn, None{}, {==}, Rp.tokens(Kn.Known.word(), Some{Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}, tokens.inc(r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.inc()), Some{Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}), Some{Con{t7, Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}}, tokens.inc(r), d, dn, None{}, {==}, Rp.tokens(Kn.Known.inc(), Some{Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}, t18, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.nat()), Some{Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}), Some{Con{t6, Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}}, t18, d, dn, None{}, {==}, Rp.tokens(Kn.Known.nat(), Some{Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}, Kn.Reader.sums(r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.mul()), Some{Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}), Some{Con{t5, Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}}, Kn.Reader.tokens(Kn.Known.mul(), t15), d, dn, None{}, {==}, Rp.tokens(Kn.Known.mul(), Some{Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}, t15, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.sub()), Some{Con{t3, Con{t1, Con{t2, Nil{}}}}}), Some{Con{t4, Con{t3, Con{t1, Con{t2, Nil{}}}}}}, t15, d, dn, None{}, {==}, Rp.tokens(Kn.Known.sub(), Some{Con{t3, Con{t1, Con{t2, Nil{}}}}}, tokens.cmp(r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.cmp()), Some{Con{t1, Con{t2, Nil{}}}}), Some{Con{t3, Con{t1, Con{t2, Nil{}}}}}, tokens.cmp(r), d, dn, None{}, {==}, Rp.tokens(Kn.Known.cmp(), Some{Con{t1, Con{t2, Nil{}}}}, Kn.Reader.tokens(t19, t13), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(t19), Some{Con{t2, Nil{}}}), Some{Con{t1, Con{t2, Nil{}}}}, Kn.Reader.tokens(t19, t13), d, dn, None{}, {==}, Rp.tokens(t19, Some{Con{t2, Nil{}}}, t13, d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.add()), Some{Nil{}}), Some{Con{t2, Nil{}}}, t13, d, dn, None{}, {==}, Rp.tokens(Kn.Known.add(), Some{Nil{}}, r, d, dn, None{}, t)))))))))))))))))))))))))))
