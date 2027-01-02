import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/fun_names.bend as Fun
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Code/proofs/made.bend as Mk
import ../impl.bend as Sb
import ../../../../Shared/proofs/split.bend as By
import ../../Link/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../Wasm/Build/proofs/terms.bend as Te3

# Code names: every def home named by a Native function is found by Bodies.homes
# ==============================================================================
#
# Proves that if Fun.Funs.has(fs, s, k) == True, then Nt.Home.def{s, k} appears in
# Sb.Bodies.homes(Sb.Funs.bodies(fs, bs), r). This connects Build/proofs/join_names.bend
# to SPIR-V's Walk in Build/impl.bend.

def W32.has(w: Cd.Word32, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match w:
    case Cd.Word32.fn{f}:
      Fun.Fn.is(f, s, k)
    case _:
      False{}

def Ws.has(ws: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{w, rest}:
      Bool.or(W32.has(w, s, k), Ws.has(rest, s, k))

def Ref.has(r: Cd.Ref, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match r:
    case Cd.Ref.const{lo, hi}:
      Bool.or(W32.has(lo, s, k), W32.has(hi, s, k))
    case _:
      False{}

def ff.Yes(-w: Nt.Wd, -s: Nt.Side, -k: Fun.Name(), hw: {False{} == True{} : Bool}) -> K.Yes(Ref.has(Cd.Wd.ref(w), s, k)):
  K.ff(K.Yes(Ref.has(Cd.Wd.ref(w), s, k)), hw)


def Mode.has(m: Cd.Mode, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match m:
    case Cd.Mode{_, _, _, ks}:
      Ws.has(ks, s, k)

def Instr.has(i: Cd.Instr, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      Bool.or(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)))

def Instrs.has(xs: List<&2, Cd.Instr>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Bool.or(Instr.has(i, s, k), Instrs.has(rest, s, k))

def Out.has(o: Cd.Out, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.has(xs, s, k)

def Body.has(b: Cd.Body, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match b:
    case Cd.Body{_, _, _, ws}:
      Ws.has(ws, s, k)

def Bodies.has(bs: List<&2, Cd.Body>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, rest}:
      Bool.or(Body.has(b, s, k), Bodies.has(rest, s, k))

# Words.homes and Bodies.homes
# ----------------------------

def words.homes.acc(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +h: Nt.Home,
  hr: K.Yes(Bp.Homes.has(r, h))) -> K.Yes(Bp.Homes.has(Sb.Words.homes(ws, r), h)):
  match ws:
    case Nil{}:
      hr
    case Con{Cd.Word32.fn{Nt.Fn.def{+s0, +k0, _}}, +rest}:
      words.homes.acc(rest, Con{Nt.Home.def{s0, k0}, r}, h,
        Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s0, k0}, h), Bp.Homes.has(r, h), hr))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.homes.acc(rest, r, h, hr)
    case Con{Cd.Word32.k{_}, +rest}:
      words.homes.acc(rest, r, h, hr)
    case Con{Cd.Word32.label{_}, +rest}:
      words.homes.acc(rest, r, h, hr)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.homes.acc(rest, r, h, hr)

def bodies.homes.acc(bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>, +h: Nt.Home,
  hr: K.Yes(Bp.Homes.has(r, h))) -> K.Yes(Bp.Homes.has(Sb.Bodies.homes(bs, r), h)):
  match bs:
    case Nil{}:
      hr
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      bodies.homes.acc(rest, Sb.Words.homes(ws, r), h, words.homes.acc(ws, r, h, hr))

def words.homes.has(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(),
  hw: K.Yes(Ws.has(ws, s, k))) -> K.Yes(Bp.Homes.has(Sb.Words.homes(ws, r), Nt.Home.def{s, k})):
  match ws:
    case Nil{}:
      K.ff(K.Yes(Te2.has.def(r, s, k)), hw)
    case Con{Cd.Word32.fn{Nt.Fn.def{+s0, +k0, _}}, +rest}:
      Boo.or.case(Te3.is_eq.def(s0, k0, s, k), Ws.has(rest, s, k),
        K.Yes(Bp.Homes.has(Sb.Words.homes(rest, Con{Nt.Home.def{s0, k0}, r}), Nt.Home.def{s, k})), hw,
        eq => words.homes.acc(rest, Con{Nt.Home.def{s0, k0}, r}, Nt.Home.def{s, k},
          Boo.or.l(Te3.is_eq.def(s0, k0, s, k), Te2.has.def(r, s, k), eq)),
        more => words.homes.has(rest, Con{Nt.Home.def{s0, k0}, r}, s, k, more))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.homes.has(rest, r, s, k, hw)
    case Con{Cd.Word32.k{_}, +rest}:
      words.homes.has(rest, r, s, k, hw)
    case Con{Cd.Word32.label{_}, +rest}:
      words.homes.has(rest, r, s, k, hw)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.homes.has(rest, r, s, k, hw)

def bodies.homes.has(bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(),
  hb: K.Yes(Bodies.has(bs, s, k))) -> K.Yes(Bp.Homes.has(Sb.Bodies.homes(bs, r), Nt.Home.def{s, k})):
  match bs:
    case Nil{}:
      K.ff(K.Yes(Te2.has.def(r, s, k)), hb)
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Boo.or.case(Ws.has(ws, s, k), Bodies.has(rest, s, k),
        K.Yes(Bp.Homes.has(Sb.Bodies.homes(rest, Sb.Words.homes(ws, r)), Nt.Home.def{s, k})), hb,
        h1 => bodies.homes.acc(rest, Sb.Words.homes(ws, r), Nt.Home.def{s, k}, words.homes.has(ws, r, s, k, h1)),
        h2 => bodies.homes.has(rest, Sb.Words.homes(ws, r), s, k, h2))

# Instrs.words preserves W32.has
# ------------------------------

def ws.app.has(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Bool.or(Ws.has(xs, s, k), Ws.has(ys, s, k)))) -> K.Yes(Ws.has(Te2.append.of4(xs, ys), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{+w, +rest}:
      +t3 = Ws.has(rest, s, k)
      +t2 = W32.has(w, s, k)
      -t1 = Ws.has(Te2.append.of4(rest, ys), s, k)
      Boo.or.case(Bool.or(t2, t3), Ws.has(ys, s, k),
        K.Yes(Bool.or(t2, t1)), h,
        h1 => Boo.or.case(t2, t3,
          K.Yes(Bool.or(t2, t1)), h1,
          hw => Boo.or.l(t2, t1, hw),
          hr => Boo.or.r(t2, t1,
            ws.app.has(rest, ys, s, k, Boo.or.l(t3, Ws.has(ys, s, k), hr)))),
        hy => Boo.or.r(t2, t1,
          ws.app.has(rest, ys, s, k, Boo.or.r(t3, Ws.has(ys, s, k), hy))))

def ws.rev.go.has(xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Bool.or(Ws.has(xs, s, k), Ws.has(acc, s, k)))) -> K.Yes(Ws.has(Te2.go.of2(xs, acc), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{+w, +rest}:
      -t4 = Ws.has(acc, s, k)
      +t3 = W32.has(w, s, k)
      +t2 = Ws.has(rest, s, k)
      -t1 = Bool.or(t3, t4)
      ws.rev.go.has(rest, Con{w, acc}, s, k,
        Boo.or.case(Bool.or(t3, t2), t4,
          K.Yes(Bool.or(t2, t1)), h,
          h1 => Boo.or.case(t3, t2,
            K.Yes(Bool.or(t2, t1)), h1,
            hw => Boo.or.r(t2, t1, Boo.or.l(t3, t4, hw)),
            hr => Boo.or.l(t2, t1, hr)),
          ha => Boo.or.r(t2, t1, Boo.or.r(t3, t4, ha))))

def ref.mode.has(r: Cd.Ref, +at: U32, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Ref.has(r, s, k))) -> K.Yes(Mode.has(Cd.Ref.mode(r, at), s, k)):
  match r:
    case Cd.Ref.local{_}:
      K.ff(K.Yes(False{}), h)
    case Cd.Ref.const{+lo, +hi}:
      +t2 = W32.has(lo, s, k)
      -t1 = Bool.or(W32.has(hi, s, k), False{})
      Boo.or.case(t2, W32.has(hi, s, k),
        K.Yes(Bool.or(t2, t1)), h,
        h1 => Boo.or.l(t2, t1, h1),
        h2 => Boo.or.r(t2, t1, Boo.or.l(W32.has(hi, s, k), False{}, h2)))
    case Cd.Ref.cell{_, _}:
      K.ff(K.Yes(False{}), h)
    case Cd.Ref.reg{_}:
      K.ff(K.Yes(False{}), h)
    case Cd.Ref.any{}:
      K.ff(K.Yes(False{}), h)

def mode.words.has(m: Cd.Mode, +r: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Bool.or(Mode.has(m, s, k), Ws.has(r, s, k)))) -> K.Yes(Ws.has(Cd.Mode.words(m, r), s, k)):
  match m:
    case Cd.Mode{_, _, _, +ks}:
      ws.app.has(ks, r, s, k, h)

def instrs.words.has(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Bool.or(Instrs.has(xs, s, k), Ws.has(ks, s, k)))) -> K.Yes(Ws.has(Cd.Instrs.words(xs, at, ks), s, k)):
  match xs:
    case Nil{}:
      ws.rev.go.has(ks, xs, s, k, Boo.or.l(Ws.has(ks, s, k), False{}, h))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      -t10 = Ws.has(ks, s, k)
      +t9 = Ref.has(y, s, k)
      +t4 = Instrs.has(rest, s, k)
      +t1 = W32.has(d, s, k)
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +t6 = Cd.Mode.words(l, Nil{})
      +t5 = Te2.sub.of2(a2, l)
      +t3 = Te2.words.words(m, l)
      +ks2 = List.reverse.go(&2, Cd.Word32, t3, ks)
      -t8 = Ws.has(ks2, s, k)
      +next = Cd.Instrs.words(rest, t5, ks2)
      -t2 = Ws.has(next, s, k)
      -t7 = K.Yes(Bool.or(t1, t2))
      {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => Boo.or.case(Bool.or(Bool.or(Ref.has(x, s, k), Bool.or(t9, t1)), t4), t10, t7, h, h1 => Boo.or.case(Bool.or(Ref.has(x, s, k), Bool.or(t9, t1)), t4, t7, h1, hi => Boo.or.case(Ref.has(x, s, k), Bool.or(t9, t1), t7, hi, hx => Boo.or.r(t1, t2, instrs.words.has(rest, t5, ks2, s, k, Boo.or.r(t4, t8, ws.rev.go.has(t3, ks, s, k, Boo.or.l(Ws.has(t3, s, k), t10, mode.words.has(m, t6, s, k, Boo.or.l(Mode.has(m, s, k), Ws.has(t6, s, k), ref.mode.has(x, at, s, k, hx)))))))), hyz => Boo.or.case(t9, t1, t7, hyz, hy => Boo.or.r(t1, t2, instrs.words.has(rest, t5, ks2, s, k, Boo.or.r(t4, t8, ws.rev.go.has(t3, ks, s, k, Boo.or.l(Ws.has(t3, s, k), t10, mode.words.has(m, t6, s, k, Boo.or.r(Mode.has(m, s, k), Ws.has(t6, s, k), mode.words.has(l, Nil{}, s, k, Boo.or.l(Mode.has(l, s, k), False{}, ref.mode.has(y, a2, s, k, hy)))))))))), hd => Boo.or.l(t1, t2, hd))), hr => Boo.or.r(t1, t2, instrs.words.has(rest, t5, ks2, s, k, Boo.or.l(t4, t8, hr)))), hk => Boo.or.r(t1, t2, instrs.words.has(rest, t5, ks2, s, k, Boo.or.r(t4, t8, ws.rev.go.has(t3, ks, s, k, Boo.or.r(Ws.has(t3, s, k), t10, hk)))))); \{}}; \{}} : @x2: Cd.Mode -> @y2: Cd.Mode -> K.Yes(Ws.has(Cd.Modes.instr(x2, y2, Ma.Op.number(o), e, d, next), s, k))}(m, l)

# Out combinators are monotone in their tail Out
# ----------------------------------------------

def out.ins.tail(o: Cd.Out, +i: Cd.Instr, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(o, s, k))) -> K.Yes(Out.has(Cd.Out.ins(o, i), s, k)):
  match o:
    case Cd.Out{_, _, +xs}:
      Boo.or.r(Instr.has(i, s, k), Instrs.has(xs, s, k), h)

def tail.on(ms: List<&2, Mk.Mark>, +z: Cd.Out, +s: Nt.Side, +k: Fun.Name(), h: K.Yes(Out.has(z, s, k))) -> K.Yes(Out.has(Mk.Marks.on(ms, z), s, k)):
  match ms:
    case Nil{}:
      h
    case Con{Mk.Mark.ins{+i}, +rest}:
      out.ins.tail(Mk.Marks.on(rest, z), i, s, k, tail.on(rest, z, s, k, h))
    case Con{Mk.Mark.uses{+d}, +rest}:
      {\{Cd.Out: _ => _ => _ => h2 => h2; \{}} : @o2: Cd.Out -> @h2: K.Yes(Out.has(o2, s, k)) -> K.Yes(Out.has(Cd.Out.uses(o2, d), s, k))}(Mk.Marks.on(rest, z), tail.on(rest, z, s, k, h))

def tail.of(+z: Cd.Out, +s: Nt.Side, +k: Fun.Name(), +o: Cd.Out, m: Mk.Made(z, o), h: K.Yes(Out.has(z, s, k))) -> K.Yes(Out.has(o, s, k)):
  match m:
    case Tuple{+ms, +e}:
      %e : K.Yes(Out.has(_, s, k))
      tail.on(ms, z, s, k, h)

def out.ins.head(o: Cd.Out, +i: Cd.Instr, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Instr.has(i, s, k))) -> K.Yes(Out.has(Cd.Out.ins(o, i), s, k)):
  match o:
    case Cd.Out{_, _, +xs}:
      Boo.or.l(Instr.has(i, s, k), Instrs.has(xs, s, k), h)

def out.uses.keep(o: Cd.Out, +d: Nat, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(o, s, k))) -> K.Yes(Out.has(Cd.Out.uses(o, d), s, k)):
  match o:
    case Cd.Out{_, _, _}:
      h

def put.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.tail(r, Te2.Instr.k(o, x, y, d), s, k, h)

def test.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Test(o, x, y, m, r), s, k)):
  out.ins.tail(r, Cd.Instr{o, x, y, 0, Cd.Far(m, r)}, s, k, h)

def go.tail(+m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Go(m, r), s, k)):
  tail.of(r, s, k, Cd.Go(m, r), Mk.go(r, m, r, Mk.refl(r)), h)

def steps.tail(+ss: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Steps.put(ss, h0, m, r), s, k)):
  tail.of(r, s, k, Cd.Steps.put(ss, h0, m, r), Mk.steps(r, ss, h0, m, r, Mk.refl(r)), h)

def pick.out.tail(b: Bool, +a: Cd.Out, +c: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  ha: K.Yes(Out.has(a, s, k)), hc: K.Yes(Out.has(c, s, k))) -> K.Yes(Out.has(Bool.pick(Cd.Out, b, a, c), s, k)):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def exp.put.tail(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)):
  tail.of(r, s, k, Cd.Exp.put(e, d, t, r), Mk.exp(r, e, d, t, r, Mk.refl(r)), hr)

def exp.need.tail(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)):
  tail.of(r, s, k, Cd.Exp.need(e, ok, t, r), Mk.need(r, e, ok, t, r, Mk.refl(r)), hr)

def exps.need.tail(+es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Exps.need(es, t, r), s, k)):
  tail.of(r, s, k, Cd.Exps.need(es, t, r), Mk.exps_need(r, es, t, r, Mk.refl(r)), hr)

def args.one.tail(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Args.one(one, x, i, t, r), s, k)):
  tail.of(r, s, k, Cd.Args.one(one, x, i, t, r), Mk.args_one(r, one, x, i, t, r, Mk.refl(r)), hr)

def args.two.tail(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)):
  tail.of(r, s, k, Cd.Args.two(two, x, y, i, t, r), Mk.args_two(r, two, x, y, i, t, r, Mk.refl(r)), hr)

def call.put.tail(+es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: K.Yes(Out.has(r, s, k))) -> K.Yes(Out.has(Cd.Call.put(es, f, d, i, t, r), s, k)):
  tail.of(r, s, k, Cd.Call.put(es, f, d, i, t, r), Mk.call(r, es, f, d, i, t, r, Mk.refl(r)), hr)

# Forward preservation: Fun.Funs.has -> Bodies.homes
# --------------------------------------------------

def wd.ref.has(w: Nt.Wd, +s: Nt.Side, +k: Fun.Name(),
  hw: K.Yes(Fun.Wd.has(w, s, k))) -> K.Yes(Ref.has(Cd.Wd.ref(w), s, k)):
  match w:
    case Nt.Wd.fun{+f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.exp{+f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.hdr{_, +f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.ptr{_, _, _, _}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.ctor{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.odd{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.lab{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.rfl{}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.opq{}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.nil{}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.nat{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.word{_, _}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.flat{_, _}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.u32{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.none{}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.fwd{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.adr{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.num{_}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.slot{_, _}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.arr{_, _, _, _}:
      ff.Yes(w, s, k, hw)
    case Nt.Wd.raw{_}:
      ff.Yes(w, s, k, hw)

def put.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: K.Yes(Ref.has(x, s, k))) -> K.Yes(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.head(r, Te2.Instr.k(o, x, y, d), s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), hx))

def put.y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: K.Yes(Ref.has(y, s, k))) -> K.Yes(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.head(r, Te2.Instr.k(o, x, y, d), s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), Boo.or.l(Ref.has(y, s, k), False{}, hy)))

def last.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: K.Yes(Ref.has(x, s, k))) -> K.Yes(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), hx))

def last.y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: K.Yes(Ref.has(y, s, k))) -> K.Yes(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), Boo.or.l(Ref.has(y, s, k), W32.has(d, s, k), hy)))

def last.d(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hd: K.Yes(W32.has(d, s, k))) -> K.Yes(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), Boo.or.r(Ref.has(y, s, k), W32.has(d, s, k), hd)))

def test.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: K.Yes(Ref.has(x, s, k))) -> K.Yes(Out.has(Cd.Test(o, x, y, m, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, 0, Cd.Far(m, r)}, s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), hx))

def steps.join.r(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: K.Yes(Out.has(Cd.Steps.put(ys, h0, m, r), s, k))) -> K.Yes(Out.has(Cd.Steps.put(Cd.Steps.join(xs, ys), h0, m, r), s, k)):
  match xs:
    case Nil{}:
      hy
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      test.tail(o, x, y, m, Cd.Steps.put(Cd.Steps.join(rest, ys), h0, m, r), s, k, steps.join.r(rest, ys, h0, m, r, s, k, hy))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      test.tail(Ma.Op.no{o}, x, y, h0, Cd.Steps.put(Cd.Steps.join(rest, ys), h0, m, r), s, k, steps.join.r(rest, ys, h0, m, r, s, k, hy))

def pick.steps.x(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  ha: K.Yes(Out.has(Cd.Steps.put(xs, h0, m, r), s, k)), hb: K.Yes(Out.has(Cd.Steps.put(ys, h0, m, r), s, k))) ->
  K.Yes(Out.has(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b, xs, ys), h0, m, r), s, k)):
  match b:
    case True{}:
      ha
    case False{}:
      hb

def fields.is.x.non(+s0: Nt.Special, +n: Nat, +x: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: K.Yes(Ref.has(x, s, k))) ->
  K.Yes(Out.has(Cd.Steps.put(Con{Bool.pick(Cd.Step, Te2.is_eq.of2(s0, n), Te2.hit.kind(x), Te2.need.no(x)), Cd.Count.is(n, x)}, h0, m, r), s, k)):
  +t1 = Cd.Steps.put(Cd.Count.is(n, x), h0, m, r)
  By.bool(Te2.is_eq.of2(s0, n), b => K.Yes(Out.has(Cd.Steps.put(Con{Bool.pick(Cd.Step, b, Te2.hit.kind(x), Te2.need.no(x)), Cd.Count.is(n, x)}, h0, m, r), s, k)), test.x(Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed(), h0, t1, s, k, hx), test.x(Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed(), m, t1, s, k, hx))

def test.steps.x(op: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: K.Yes(Ref.has(x, s, k))) -> K.Yes(Out.has(Cd.Steps.put(Cd.Test.steps(op, x, y), h0, m, r), s, k)):
  match op:
    case Nt.Test.eq{}:
      test.x(Ma.Op.eq{}, x, y, m, r, s, k, hx)
    case Nt.Test.lt{}:
      test.x(Ma.Op.lt{}, x, y, m, r, s, k, hx)
    case Nt.Test.is_ctor{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.nat(), 33554416), m, r, s, k, hx)
    case Nt.Test.ctor{+j}:
      steps.join.r(Te.is.of(j, x), [Te.need.kind(x, j)], h0, m, r, s, k,
        test.x(Ma.Op.kind{}, x, Cd.Label(j), m, r, s, k, hx))
    case Nt.Test.count{+j, +n}:
      {\{Nt.Special.none: By.nat(n, n22 => K.Yes(Out.has(Cd.Steps.put(Cd.Count.is(n22, x), h0, m, r), s, k)), test.x(Ma.Op.high{}, x, Cd.Const(63, 16), m, r, s, k, hx), +p2 => pick.steps.x(Nat.is_lt(p2, 15n), [Te.need.Const(x, p2)], Cd.Never(x), h0, m, r, s, k, test.x(Ma.Op.high{}, x, Cd.Const(47, Te.or.of2(p2)), m, r, s, k, hx), test.x(Ma.Op.lt{}, x, Cd.Zero(), m, r, s, k, hx))); \{Nt.Special.zero: fields.is.x.non(Nt.Special.zero{}, n, x, h0, m, r, s, k, hx); \{Nt.Special.succ: fields.is.x.non(Nt.Special.succ{}, n, x, h0, m, r, s, k, hx); \{Nt.Special.wnil: fields.is.x.non(Nt.Special.wnil{}, n, x, h0, m, r, s, k, hx); \{Nt.Special.wcon: fields.is.x.non(Nt.Special.wcon{}, n, x, h0, m, r, s, k, hx); \{Nt.Special.u32: fields.is.x.non(Nt.Special.u32{}, n, x, h0, m, r, s, k, hx); \{}}}}}}} : @sp2: Nt.Special -> K.Yes(Out.has(Cd.Steps.put(Cd.Fields.is(sp2, n, x), h0, m, r), s, k))}(Nt.Special.of(j))
    case Nt.Test.exact{+j, +n}:
      steps.join.r(Bool.pick(List<&2, Cd.Step>, Te.is_eq.of(j, n), Te.is.of(j, x), Nil{}),
        Cd.Cell.is(n, j, x), h0, m, r, s, k, By.nat(n, n2 => K.Yes(Out.has(Cd.Steps.put(Cd.Cell.is(n2, j, x), h0, m, r), s, k)), test.x(Ma.Op.eq{}, x, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{j, 16}}, m, r, s, k, hx), +p => pick.steps.x(Nat.is_lt(p, 15n), [Te.need.high(x, j, p)], Cd.Never(x), h0, m, r, s, k, test.x(Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{j, Te.or.of2(p)}}, m, r, s, k, hx), test.x(Ma.Op.lt{}, x, Cd.Zero(), m, r, s, k, hx))))
    case Nt.Test.is_pair{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(6, 3), m, r, s, k, hx)
    case Nt.Test.pair{+q}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.pair(q), 1), m, r, s, k, hx)
    case Nt.Test.live{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(7, 2), m, r, s, k, hx)
    case Nt.Test.fun{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.fun(), 1), m, r, s, k, hx)
    case Nt.Test.exp{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.exp(), 1), m, r, s, k, hx)
    case Nt.Test.is_lab{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.lab(), 1), m, r, s, k, hx)
    case Nt.Test.lab{+j}:
      test.x(Ma.Op.eq{}, x, Cd.Wd.ref(Nt.Wd.lab{j}), m, r, s, k, hx)
    case Nt.Test.same{}:
      test.x(Ma.Op.eq{}, x, y, m, r, s, k, hx)
    case Nt.Test.rfl{}:
      test.x(Ma.Op.eq{}, x, Cd.Wd.ref(Nt.Wd.rfl{}), m, r, s, k, hx)
    case Nt.Test.nil{}:
      test.x(Ma.Op.eq{}, x, Cd.Wd.ref(Nt.Wd.nil{}), m, r, s, k, hx)
    case Nt.Test.con{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.con(), 1), m, r, s, k, hx)
    case Nt.Test.none{}:
      test.x(Ma.Op.eq{}, x, Cd.None64(), m, r, s, k, hx)
    case Nt.Test.small{}:
      test.x(Ma.Op.near{}, x, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), m, r, s, k, hx)
    case Nt.Test.bits{}:
      test.x(Ma.Op.high{}, x, Cd.Const(4294967167, Wo.Word.false()), m,
        Cd.Steps.put([Cd.Step.need{Ma.Op.kind{}, y, Cd.Kinds(Wo.Kind.word(0n), 32)}], h0, m, r), s, k, hx)
    case Nt.Test.num{+t}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Num.kind(t), 1), m, r, s, k, hx)
    case Nt.Test.rel{+rl}:
      match rl:
        case Nt.Rel.eq{}:
          test.x(Ma.Op.eq{}, x, y, m, r, s, k, hx)
        case Nt.Rel.lt{}:
          test.x(Ma.Op.lt{}, x, y, m, r, s, k, hx)
        case Nt.Rel.bit{}:
          test.x(Ma.Op.low{}, x, Cd.Const(1, 1), m, r, s, k, hx)
    case Nt.Test.ptr{}:
      test.x(Ma.Op.high{}, x, Cd.Const(32, 32), m, r, s, k, hx)
    case Nt.Test.data{}:
      test.x(Ma.Op.high{}, x, Cd.Const(16, 16), m, r, s, k, hx)
    case Nt.Test.fwd{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.fwd(), 1), m, r, s, k, hx)
    case Nt.Test.arr{}:
      test.x(Ma.Op.high{}, x, Cd.Const(2147483648, 2147483648), m, r, s, k, hx)
    case Nt.Test.unique{}:
      test.x(Ma.Op.high{}, x, Cd.Const(64, 64), m, r, s, k, hx)

def exp.put.has(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  he: K.Yes(Fun.Exp.has(e, s, k))) -> K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)):
  match e:
    case Nt.Exp.imm{+w}:
      out.uses.keep(Cd.Put(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r), d, s, k, put.x(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, s, k, wd.ref.has(w, s, k, he)))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +t1 = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, t1)
      +hh : K.Yes(Out.has(h, s, k)) =
        Boo.or.case(Fun.Exp.has(a, s, k), Fun.Exp.has(b, s, k), K.Yes(Out.has(h, s, k)), he,
          ha => exp.put.has(a, d, t, t1, s, k, ha),
          hb => exp.put.tail(a, d, t, t1, s, k, go.tail(Cd.Out.count(r), m, s, k, exp.put.has(b, d, t, r, s, k, hb))))
      +q = Te2.put.steps(op, x, t, y, ok, u, h, m)
      +hq = steps.tail(Te2.steps.ref(op, x, t, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h, s, k, hh)
      +p = Te2.pick.put(y, ok, q, u)
      +hp = pick.out.tail(Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), s, k, hq, exp.put.tail(y, u, u, q, s, k, hq))
      pick.out.tail(Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), s, k, hp, exp.put.tail(x, t, t, p, s, k, hp))
    case Nt.Exp.loc{_}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.reg{_}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.load{_, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.field{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.byte{_, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.op{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)

def exp.need.has(e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  he: K.Yes(Fun.Exp.has(e, s, k)),
  href: K.Yes(Ref.has(Cd.Exp.ref(e, ok, t), s, k)) -> K.Yes(Out.has(r, s, k))) ->
  K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)):
  match e:
    case Nt.Exp.imm{+w}:
      href(wd.ref.has(w, s, k, he))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      exp.put.has(e, t, t, r, s, k, he)
    case Nt.Exp.loc{_}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.reg{_}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.load{_, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.field{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.byte{_, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.op{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)

def args.one.has(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: K.Yes(Fun.Exp.has(x, s, k))) -> K.Yes(Out.has(Cd.Args.one(one, x, i, t, r), s, k)):
  exp.need.has(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), s, k, hx,
    hr => put.x(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, s, k, hr))

def args.two.has(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hxy: K.Yes(Bool.or(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k)))) -> K.Yes(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)):
  +t1 = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, t1, Cd.Exp.ref(y, ok, u), i, r)
  Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), K.Yes(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)), hxy,
    hx => exp.need.has(x, True{}, t, Cd.Exp.need(y, ok, u, o), s, k, hx,
      hr => exp.need.tail(y, ok, u, o, s, k, put.x(two, t1, Cd.Exp.ref(y, ok, u), i, r, s, k, hr))),
    hy => exp.need.tail(x, True{}, t, Cd.Exp.need(y, ok, u, o), s, k,
      exp.need.has(y, ok, u, o, s, k, hy, hr => put.y(two, t1, Cd.Exp.ref(y, ok, u), i, r, s, k, hr))))

def exps.fields.any(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +r2: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(es, s, k)),
  hlift: K.Yes(Out.has(Cd.Fields.put(es, i, t, r), s, k)) -> K.Yes(Out.has(r2, s, k))) ->
  K.Yes(Out.has(Cd.Exps.need(es, t, r2), s, k)):
  match es:
    case Nil{}:
      K.ff(K.Yes(Out.has(r2, s, k)), hes)
    case Con{+x, Nil{}}:
      +t1 = Fun.Exp.has(x, s, k)
      +hx : K.Yes(t1) =
        Boo.or.case(t1, False{}, K.Yes(t1), hes, a => a, f => K.ff(K.Yes(t1), f))
      exp.need.has(x, False{}, t, r2, s, k, hx,
        hr => hlift(put.x(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, s, k, hr)))
    case Con{+x, Con{+y, +rest}}:
      +t6 = Cd.Exp.ref(x, False{}, t)
      +u = Cd.Exp.next(x, False{}, t)
      +t5 = Cd.Exp.ref(y, False{}, u)
      +v = Cd.Exp.next(y, False{}, u)
      +t4 = Cd.Exps.need(rest, v, r2)
      +t2 = Cd.Exp.need(y, False{}, u, t4)
      -t7 = K.Yes(Out.has(Cd.Exp.need(x, False{}, t, t2), s, k))
      +fp = Cd.Fields.put(rest, 2n+i, v, r)
      -t3 = K.Yes(Out.has(Cd.Put(Ma.Op.cell_two{}, t6, t5, i, fp), s, k))
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), Fun.Exps.has(rest, s, k)), @f: (t3 -> K.Yes(Out.has(r2, s, k))) -> t7, hes, hx => f => exp.need.has(x, False{}, t, t2, s, k, hx,
          hr => exp.need.tail(y, False{}, u, t4, s, k,
            exps.need.tail(rest, v, r2, s, k, f(put.x(Ma.Op.cell_two{}, t6, t5, i, fp, s, k, hr))))), hyr => Boo.or.case(Fun.Exp.has(y, s, k), Fun.Exps.has(rest, s, k), @f: (t3 -> K.Yes(Out.has(r2, s, k))) -> t7, hyr, hy => f => exp.need.tail(x, False{}, t, t2, s, k,
            exp.need.has(y, False{}, u, t4, s, k, hy,
              hr => exps.need.tail(rest, v, r2, s, k, f(put.y(Ma.Op.cell_two{}, t6, t5, i, fp, s, k, hr))))), hrest => f => exp.need.tail(x, False{}, t, t2, s, k,
            exp.need.tail(y, False{}, u, t4, s, k,
              exps.fields.any(rest, 2n+i, v, r, r2, s, k, hrest,
                h => f(put.tail(Ma.Op.cell_two{}, t6, t5, i, fp, s, k, h)))))))(hlift)

def cell.fields.has.other(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(Con{x, Con{y, Nil{}}}, s, k))) ->
  K.Yes(Out.has(Te.need.need(x, i, y, r), s, k)):
  +t1 = Fun.Exp.has(y, s, k)
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Te2.Put.cell_two(x, i, y, ok, u, r)
  +t2 = Cd.Exp.need(y, ok, u, o)
  Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t1, False{}),
    K.Yes(Out.has(Cd.Exp.need(x, True{}, i, t2), s, k)), hes,
    hx => exp.need.has(x, True{}, i, t2, s, k, hx,
      hr => exp.need.tail(y, ok, u, o, s, k, put.x(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, s, k, hr))),
    hy0 => exp.need.tail(x, True{}, i, t2, s, k,
      exp.need.has(y, ok, u, o, s, k,
        Boo.or.case(t1, False{}, K.Yes(t1), hy0, a => a, f => K.ff(K.Yes(t1), f)),
        hr => put.y(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, s, k, hr))))

def cell.fields.has(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(es, s, k))) -> K.Yes(Out.has(Cd.Cell.fields(ty, es, i, r), s, k)):
  match es:
    case Nil{}:
      K.ff(K.Yes(Out.has(Cd.Cell.fields(ty, es, i, r), s, k)), hes)
    case Con{+x, Nil{}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es, i, r), Te2.need.put(es, i, r), {\{Nt.Cell.pair: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @ty2: Nt.Cell -> {Cd.Cell.fields(ty2, Con{x, Nil{}}, i, r) == Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)) : Cd.Out}}(ty)) : K.Yes(Out.has(_, s, k))
      exps.fields.any(es, 0n, i, r, Cd.Fields.put(es, 0n, i, r), s, k, hes, h => h)
    case Con{+x, Con{+y, Nil{}}}:
      +t2 = Fun.Exp.has(y, s, k)
      {\{Nt.Cell.pair: \{Bk.Quan.Q0: (+u = Cd.Exp.next(x, False{}, i); +o1 = Te2.Put.store(x, i, r); +o2 = Te2.Put.cell(y, u, o1); +t1 = Cd.Exp.need(y, True{}, u, o2); Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t2, False{}), K.Yes(Out.has(Cd.Exp.need(x, False{}, i, t1), s, k)), hes, hx => exp.need.has(x, False{}, i, t1, s, k, hx, hr => exp.need.tail(y, True{}, u, o2, s, k, put.tail(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, s, k, put.y(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, s, k, hr)))), hy0 => exp.need.tail(x, False{}, i, t1, s, k, exp.need.has(y, True{}, u, o2, s, k, Boo.or.case(t2, False{}, K.Yes(t2), hy0, a => a, f => K.ff(K.Yes(t2), f)), hr => put.x(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, s, k, hr))))); \{Bk.Quan.Q1: cell.fields.has.other(x, y, i, r, s, k, hes); \{Bk.Quan.Q2: cell.fields.has.other(x, y, i, r, s, k, hes); \{}}}}; \{Nt.Cell.ctor: _ => _ => cell.fields.has.other(x, y, i, r, s, k, hes); \{Nt.Cell.con: cell.fields.has.other(x, y, i, r, s, k, hes); \{Nt.Cell.fun: cell.fields.has.other(x, y, i, r, s, k, hes); \{Nt.Cell.exp: cell.fields.has.other(x, y, i, r, s, k, hes); \{Nt.Cell.frame: cell.fields.has.other(x, y, i, r, s, k, hes); \{}}}}}}} : @ty4: Nt.Cell -> K.Yes(Out.has(Cd.Cell.fields(ty4, Con{x, Con{y, Nil{}}}, i, r), s, k))}(ty)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = es
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Te2.need.put(es0, i, r), {\{Nt.Cell.pair: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @ty3: Nt.Cell -> {Cd.Cell.fields(ty3, Con{x, Con{y, Con{z, rest}}}, i, r) == Cd.Exps.need(Con{x, Con{y, Con{z, rest}}}, i, Cd.Fields.put(Con{x, Con{y, Con{z, rest}}}, 0n, i, r)) : Cd.Out}}(ty)) : K.Yes(Out.has(_, s, k))
      exps.fields.any(es0, 0n, i, r, Cd.Fields.put(es0, 0n, i, r), s, k, hes, h => h)

def jump.put.fn(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hf: K.Yes(W32.has(f, s, k))) -> K.Yes(Out.has(Cd.Jump.put(es, f, i, t, r), s, k)):
  match es:
    case Nil{}:
      last.d(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, s, k, hf)
    case Con{+x, Nil{}}:
      exp.need.tail(x, False{}, t, Te2.Last.jump_one(x, t, i, f, r), s, k,
        last.d(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, s, k, hf))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Te2.Last.jump_two(x, t, y, u, i, f, r)
      exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.tail(y, False{}, u, o, s, k, last.d(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hf)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      args.two.tail(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), s, k,
        jump.put.fn(Con{z, rest}, f, 2n+i, t, r, s, k, hf))

def jump.put.es(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(es, s, k))) -> K.Yes(Out.has(Cd.Jump.put(es, f, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(K.Yes(Out.has(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r), s, k)), hes)
    case Con{+x, Nil{}}:
      +t1 = Fun.Exp.has(x, s, k)
      +hx : K.Yes(t1) =
        Boo.or.case(t1, False{}, K.Yes(t1), hes, a => a, e => K.ff(K.Yes(t1), e))
      exp.need.has(x, False{}, t, Te2.Last.jump_one(x, t, i, f, r), s, k, hx,
        hr => last.x(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, s, k, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +t3 = Fun.Exp.has(y, s, k)
      +u = Cd.Exp.next(x, False{}, t)
      +o = Te2.Last.jump_two(x, t, y, u, i, f, r)
      +t2 = Cd.Exp.need(y, False{}, u, o)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t3, False{}),
        K.Yes(Out.has(Cd.Exp.need(x, False{}, t, t2), s, k)), hes,
        hx => exp.need.has(x, False{}, t, t2, s, k, hx,
          hr => exp.need.tail(y, False{}, u, o, s, k, last.x(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hr))),
        hy0 => exp.need.tail(x, False{}, t, t2, s, k,
          exp.need.has(y, False{}, u, o, s, k,
            Boo.or.case(t3, False{}, K.Yes(t3), hy0, a => a, e => K.ff(K.Yes(t3), e)),
            hr => last.y(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hr))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +t5 = Fun.Exp.has(y, s, k)
      +next = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      -t4 = K.Yes(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k))
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t5, Fun.Exps.has(Con{z, rest}, s, k)),
        t4, hes,
        hx => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), t5, hx)),
        hyr => Boo.or.case(t5, Fun.Exps.has(Con{z, rest}, s, k),
          t4, hyr,
          hy => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), t5, hy)),
          hrest => args.two.tail(Ma.Op.arg_two{}, x, y, i, t, next, s, k, jump.put.es(Con{z, rest}, f, 2n+i, t, r, s, k, hrest))))

def goto.put.es(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(es, s, k))) -> K.Yes(Out.has(Cd.Goto.put(es, g, n, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(K.Yes(Out.has(Cd.Exp.need(g, False{}, t, Te2.Last.goto(g, t, n, r)), s, k)), hes)
    case Con{+y, Nil{}}:
      +t1 = Fun.Exp.has(y, s, k)
      +u = Cd.Exp.next(g, False{}, t)
      +o = Te2.Last.goto_one(g, t, y, u, i, n, r)
      +hy : K.Yes(t1) =
        Boo.or.case(t1, False{}, K.Yes(t1), hes, a => a, e => K.ff(K.Yes(t1), e))
      exp.need.tail(g, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.has(y, False{}, u, o, s, k, hy, hr => last.y(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +next = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exps.has(Con{y, Nil{}}, s, k),
        K.Yes(Out.has(Cd.Args.one(Ma.Op.arg{}, x, i, t, next), s, k)), hes,
        hx => args.one.has(Ma.Op.arg{}, x, i, t, next, s, k, hx),
        hy => args.one.tail(Ma.Op.arg{}, x, i, t, next, s, k, goto.put.es(Con{y, Nil{}}, g, n, 1n+i, t, r, s, k, hy)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +t3 = Fun.Exp.has(y, s, k)
      +next = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      -t2 = K.Yes(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k))
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t3, Fun.Exps.has(Con{z, rest}, s, k)),
        t2, hes,
        hx => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), t3, hx)),
        hyr => Boo.or.case(t3, Fun.Exps.has(Con{z, rest}, s, k),
          t2, hyr,
          hy => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), t3, hy)),
          hrest => args.two.tail(Ma.Op.arg_two{}, x, y, i, t, next, s, k, goto.put.es(Con{z, rest}, g, n, 2n+i, t, r, s, k, hrest))))

def call.put.es(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: K.Yes(Fun.Exps.has(es, s, k))) -> K.Yes(Out.has(Cd.Call.put(es, f, d, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(K.Yes(Out.has(Cd.Out.uses(Te2.Last.call(f, d, r), d), s, k)), hes)
    case Con{+x, Nil{}}:
      +t1 = Fun.Exp.has(x, s, k)
      +o = Cd.Out.uses(Te2.Last.call_one(x, t, f, i, d, r), d)
      +hx : K.Yes(t1) =
        Boo.or.case(t1, False{}, K.Yes(t1), hes, a => a, e => K.ff(K.Yes(t1), e))
      exp.need.has(x, False{}, t, o, s, k, hx,
        hr => out.uses.keep(Te2.Last.call_one(x, t, f, i, d, r), d, s, k,
          last.x(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +next = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exps.has(Con{y, Nil{}}, s, k),
        K.Yes(Out.has(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, next), s, k)), hes,
        hx => args.one.has(Ma.Op.call_arg{}, x, i, t, next, s, k, hx),
        hy => args.one.tail(Ma.Op.call_arg{}, x, i, t, next, s, k, call.put.es(Con{y, Nil{}}, f, d, 1n+i, t, r, s, k, hy)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +t4: Ma.Op = Ma.Op.call_arg_two{}
      +t3 = Fun.Exp.has(y, s, k)
      +next = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      -t2 = K.Yes(Out.has(Cd.Args.two(t4, x, y, i, t, next), s, k))
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(t3, Fun.Exps.has(Con{z, rest}, s, k)),
        t2, hes,
        hx => args.two.has(t4, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), t3, hx)),
        hyr => Boo.or.case(t3, Fun.Exps.has(Con{z, rest}, s, k),
          t2, hyr,
          hy => args.two.has(t4, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), t3, hy)),
          hrest => args.two.tail(t4, x, y, i, t, next, s, k, call.put.es(Con{z, rest}, f, d, 2n+i, t, r, s, k, hrest))))

def ins.code.has(c: Nt.Ins, +n: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hc: K.Yes(Fun.Ins.has(c, s, k))) -> K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)):
  match c:
    case Nt.Ins.let{+e, +d}:
      +t1 = Cd.Ins.code(d, 1n+n, r)
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Ins.has(d, s, k),
        K.Yes(Out.has(Cd.Exp.put(e, n, n, t1), s, k)), hc,
        he => exp.put.has(e, n, n, t1, s, k, he),
        hd => exp.put.tail(e, n, n, t1, s, k, ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      +t2 = Cd.Exp.need(y, ok, u, st)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Ins.has(a, s, k), Fun.Ins.has(b, s, k)),
        K.Yes(Out.has(Cd.Exp.need(x, True{}, n, t2), s, k)), hc,
        hx => exp.need.has(x, True{}, n, t2, s, k, hx,
          hr => exp.need.tail(y, ok, u, st, s, k,
            test.steps.x(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h, s, k, hr))),
        hab => exp.need.tail(x, True{}, n, t2, s, k,
          exp.need.tail(y, ok, u, st, s, k,
            steps.tail(Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
              Boo.or.case(Fun.Ins.has(a, s, k), Fun.Ins.has(b, s, k), K.Yes(Out.has(h, s, k)), hab,
                ha => ins.code.has(a, n, m, s, k, ha),
                hb => tail.of(m, s, k, Cd.Ins.code(a, n, m), Mk.ins_code(m, a, n, m, Mk.refl(m)), ins.code.has(b, n, r, s, k, hb)))))))
    case Nt.Ins.cell{+ty, +es, +d}:
      +t3 = Cd.Ins.code(d, 1n+n, r)
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k),
        K.Yes(Out.has(Cd.Cell.put(ty, es, n, t3), s, k)), hc,
        hes => cell.fields.has(ty, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(ty)}, n, t3), s, k, hes),
        hd => tail.of(t3, s, k, Cd.Cell.put(ty, es, n, t3), (+a = Cd.Const(Cd.Cell.asks(ty), 0); +b = {Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(ty)} : Cd.Ref}; Mk.cell_fields(t3, ty, es, n, Cd.Give(Ma.Op.new{}, a, b, n, t3), Mk.give(t3, Ma.Op.new{}, a, b, n, t3, Mk.refl(t3)))), ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.call{+u, +es, +d}:
      +t4 = Cd.Ins.code(d, 1n+n, r)
      +fref : Cd.Ref = Te.const.fn(u)
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k),
        K.Yes(Out.has(Cd.Call.put(es, fref, n, 0n, n, t4), s, k)), hc,
        hes => call.put.es(es, fref, n, 0n, n, t4, s, k, hes),
        hd => call.put.tail(es, fref, n, 0n, n, t4, s, k, ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +t5 = Cd.Out.count(q)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), t5, Te.Put.return(q))
      +fref : Cd.Ref = Te.const.fn(f)
      +m = Cd.Call.put(es, fref, n, 0n, n, m0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(t5, m))
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      +hm : K.Yes(Out.has(m, s, k)) =
        Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k), K.Yes(Out.has(m, s, k)), hc,
          hes => call.put.es(es, fref, n, 0n, n, m0, s, k, hes),
          hd => call.put.tail(es, fref, n, 0n, n, m0, s, k,
            test.tail(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), t5, Te.Put.return(q), s, k,
              put.tail(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, s, k, ins.code.has(d, 1n+n, r, s, k, hd)))))
      exp.need.tail(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k,
        exp.need.tail(y, ok, u, st, s, k,
          steps.tail(Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
            exp.put.tail(a, n, n, Cd.Go(t5, m), s, k, go.tail(t5, m, s, k, hm)))))
    case Nt.Ins.jump{+f, +es}:
      Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k),
        K.Yes(Out.has(Cd.Jump.put(es, Cd.Word32.fn{f}, 0n, n, r), s, k)), hc,
        hf => jump.put.fn(es, Cd.Word32.fn{f}, 0n, n, r, s, k, hf),
        hes => jump.put.es(es, Cd.Word32.fn{f}, 0n, n, r, s, k, hes))
    case Nt.Ins.goto{+e, +es}:
      goto.put.es(es, e, Te2.k.of2(es), 0n, n, r, s, k, hc)
    case Nt.Ins.store{_, _, _, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.set{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.put{_, _, _, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.grow{_, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_get{_, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_set{_, _, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_grow{_, _}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.ret{_}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.trap{}:
      K.ff(K.Yes(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)

def funs.bodies.has(fs: List<&2, Nt.Fun>, +bs: List<&2, Cd.Body>, +s: Nt.Side, +k: Fun.Name(),
  hfs: K.Yes(Fun.Funs.has(fs, s, k))) -> K.Yes(Bodies.has(Sb.Funs.bodies(fs, bs), s, k)):
  match fs:
    case Nil{}:
      K.ff(K.Yes(Bodies.has(bs, s, k)), hfs)
    case Con{+f, +rest}:
      +t2 = Body.has(Cd.Fun.body(f), s, k)
      -t1 = Bodies.has(Sb.Funs.bodies(rest, bs), s, k)
      Boo.or.case(Fun.Fun.has(f, s, k), Fun.Funs.has(rest, s, k),
        K.Yes(Bool.or(t2, t1)), hfs,
        h1 => Boo.or.l(t2, t1, {\{Nt.Fun: g => +n => +c => hf2 => {\{Cd.Out: cnt => _ => +xs => h22 => instrs.words.has(xs, U32.shln(cnt, 2n), Nil{}, s, k, Boo.or.l(Instrs.has(xs, s, k), False{}, h22)); \{}} : @o2: Cd.Out -> @h22: K.Yes(Out.has(o2, s, k)) -> K.Yes(Body.has(Cd.Out.body(o2, g, n), s, k))}(Te.code.Out(c, n), ins.code.has(c, n, Cd.Out{0, n, Nil{}}, s, k, hf2)); \{}} : @f2: Nt.Fun -> @hf2: K.Yes(Fun.Fun.has(f2, s, k)) -> K.Yes(Body.has(Cd.Fun.body(f2), s, k))}(f, h1)),
        h2 => Boo.or.r(t2, t1, funs.bodies.has(rest, bs, s, k, h2)))

def bodies.has.tail(fs: List<&2, Nt.Fun>, +bs: List<&2, Cd.Body>, +s: Nt.Side, +k: Fun.Name(),
  hbs: K.Yes(Bodies.has(bs, s, k))) -> K.Yes(Bodies.has(Sb.Funs.bodies(fs, bs), s, k)):
  match fs:
    case Nil{}:
      hbs
    case Con{+f, +rest}:
      Boo.or.r(Body.has(Cd.Fun.body(f), s, k), Bodies.has(Sb.Funs.bodies(rest, bs), s, k), bodies.has.tail(rest, bs, s, k, hbs))
