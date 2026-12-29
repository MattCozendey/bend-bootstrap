import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../impl.bend as Sb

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
  hr: Boo.True(Bp.Homes.has(r, h))) -> Boo.True(Bp.Homes.has(Sb.Words.homes(ws, r), h)):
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
  hr: Boo.True(Bp.Homes.has(r, h))) -> Boo.True(Bp.Homes.has(Sb.Bodies.homes(bs, r), h)):
  match bs:
    case Nil{}:
      hr
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      bodies.homes.acc(rest, Sb.Words.homes(ws, r), h, words.homes.acc(ws, r, h, hr))

def words.homes.has(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(),
  hw: Boo.True(Ws.has(ws, s, k))) -> Boo.True(Bp.Homes.has(Sb.Words.homes(ws, r), Nt.Home.def{s, k})):
  match ws:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(r, Nt.Home.def{s, k})), hw)
    case Con{Cd.Word32.fn{Nt.Fn.def{+s0, +k0, _}}, +rest}:
      Boo.or.case(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), Ws.has(rest, s, k),
        Boo.True(Bp.Homes.has(Sb.Words.homes(rest, Con{Nt.Home.def{s0, k0}, r}), Nt.Home.def{s, k})), hw,
        eq => words.homes.acc(rest, Con{Nt.Home.def{s0, k0}, r}, Nt.Home.def{s, k},
          Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), Bp.Homes.has(r, Nt.Home.def{s, k}), eq)),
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
  hb: Boo.True(Bodies.has(bs, s, k))) -> Boo.True(Bp.Homes.has(Sb.Bodies.homes(bs, r), Nt.Home.def{s, k})):
  match bs:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(r, Nt.Home.def{s, k})), hb)
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Boo.or.case(Ws.has(ws, s, k), Bodies.has(rest, s, k),
        Boo.True(Bp.Homes.has(Sb.Bodies.homes(rest, Sb.Words.homes(ws, r)), Nt.Home.def{s, k})), hb,
        h1 => bodies.homes.acc(rest, Sb.Words.homes(ws, r), Nt.Home.def{s, k}, words.homes.has(ws, r, s, k, h1)),
        h2 => bodies.homes.has(rest, Sb.Words.homes(ws, r), s, k, h2))

# Instrs.words preserves W32.has
# ------------------------------

def ws.app.has(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Bool.or(Ws.has(xs, s, k), Ws.has(ys, s, k)))) -> Boo.True(Ws.has(List.append(&2, Cd.Word32, xs, ys), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{+w, +rest}:
      Boo.or.case(Bool.or(W32.has(w, s, k), Ws.has(rest, s, k)), Ws.has(ys, s, k),
        Boo.True(Bool.or(W32.has(w, s, k), Ws.has(List.append(&2, Cd.Word32, rest, ys), s, k))), h,
        h1 => Boo.or.case(W32.has(w, s, k), Ws.has(rest, s, k),
          Boo.True(Bool.or(W32.has(w, s, k), Ws.has(List.append(&2, Cd.Word32, rest, ys), s, k))), h1,
          hw => Boo.or.l(W32.has(w, s, k), Ws.has(List.append(&2, Cd.Word32, rest, ys), s, k), hw),
          hr => Boo.or.r(W32.has(w, s, k), Ws.has(List.append(&2, Cd.Word32, rest, ys), s, k),
            ws.app.has(rest, ys, s, k, Boo.or.l(Ws.has(rest, s, k), Ws.has(ys, s, k), hr)))),
        hy => Boo.or.r(W32.has(w, s, k), Ws.has(List.append(&2, Cd.Word32, rest, ys), s, k),
          ws.app.has(rest, ys, s, k, Boo.or.r(Ws.has(rest, s, k), Ws.has(ys, s, k), hy))))

def ws.rev.go.has(xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Bool.or(Ws.has(xs, s, k), Ws.has(acc, s, k)))) -> Boo.True(Ws.has(List.reverse.go(&2, Cd.Word32, xs, acc), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{+w, +rest}:
      ws.rev.go.has(rest, Con{w, acc}, s, k,
        Boo.or.case(Bool.or(W32.has(w, s, k), Ws.has(rest, s, k)), Ws.has(acc, s, k),
          Boo.True(Bool.or(Ws.has(rest, s, k), Bool.or(W32.has(w, s, k), Ws.has(acc, s, k)))), h,
          h1 => Boo.or.case(W32.has(w, s, k), Ws.has(rest, s, k),
            Boo.True(Bool.or(Ws.has(rest, s, k), Bool.or(W32.has(w, s, k), Ws.has(acc, s, k)))), h1,
            hw => Boo.or.r(Ws.has(rest, s, k), Bool.or(W32.has(w, s, k), Ws.has(acc, s, k)), Boo.or.l(W32.has(w, s, k), Ws.has(acc, s, k), hw)),
            hr => Boo.or.l(Ws.has(rest, s, k), Bool.or(W32.has(w, s, k), Ws.has(acc, s, k)), hr)),
          ha => Boo.or.r(Ws.has(rest, s, k), Bool.or(W32.has(w, s, k), Ws.has(acc, s, k)), Boo.or.r(W32.has(w, s, k), Ws.has(acc, s, k), ha))))

def ref.mode.has(r: Cd.Ref, +at: U32, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Ref.has(r, s, k))) -> Boo.True(Mode.has(Cd.Ref.mode(r, at), s, k)):
  match r:
    case Cd.Ref.local{_}:
      K.ff(Boo.True(False{}), h)
    case Cd.Ref.const{+lo, +hi}:
      Boo.or.case(W32.has(lo, s, k), W32.has(hi, s, k),
        Boo.True(Bool.or(W32.has(lo, s, k), Bool.or(W32.has(hi, s, k), False{}))), h,
        h1 => Boo.or.l(W32.has(lo, s, k), Bool.or(W32.has(hi, s, k), False{}), h1),
        h2 => Boo.or.r(W32.has(lo, s, k), Bool.or(W32.has(hi, s, k), False{}), Boo.or.l(W32.has(hi, s, k), False{}, h2)))
    case Cd.Ref.cell{_, _}:
      K.ff(Boo.True(False{}), h)
    case Cd.Ref.reg{_}:
      K.ff(Boo.True(False{}), h)
    case Cd.Ref.any{}:
      K.ff(Boo.True(False{}), h)

def mode.words.has(m: Cd.Mode, +r: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Bool.or(Mode.has(m, s, k), Ws.has(r, s, k)))) -> Boo.True(Ws.has(Cd.Mode.words(m, r), s, k)):
  match m:
    case Cd.Mode{_, _, _, +ks}:
      ws.app.has(ks, r, s, k, h)

def modes.instr.has(x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Bool.or(W32.has(d, s, k), Ws.has(r, s, k)))) -> Boo.True(Ws.has(Cd.Modes.instr(x, y, o, e, d, r), s, k)):
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      h

def instrs.words.has(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Bool.or(Instrs.has(xs, s, k), Ws.has(ks, s, k)))) -> Boo.True(Ws.has(Cd.Instrs.words(xs, at, ks), s, k)):
  match xs:
    case Nil{}:
      ws.rev.go.has(ks, Nil{}, s, k, Boo.or.l(Ws.has(ks, s, k), False{}, h))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +ks2 = List.reverse.go(&2, Cd.Word32, Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), ks)
      +next = Cd.Instrs.words(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2)
      modes.instr.has(m, l, Ma.Op.number(o), e, d, next, s, k,
        Boo.or.case(Bool.or(Bool.or(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k))), Instrs.has(rest, s, k)), Ws.has(ks, s, k),
          Boo.True(Bool.or(W32.has(d, s, k), Ws.has(next, s, k))), h,
          h1 => Boo.or.case(Bool.or(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k))), Instrs.has(rest, s, k),
            Boo.True(Bool.or(W32.has(d, s, k), Ws.has(next, s, k))), h1,
            hi => Boo.or.case(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)),
              Boo.True(Bool.or(W32.has(d, s, k), Ws.has(next, s, k))), hi,
              hx => Boo.or.r(W32.has(d, s, k), Ws.has(next, s, k),
                instrs.words.has(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2, s, k,
                  Boo.or.r(Instrs.has(rest, s, k), Ws.has(ks2, s, k),
                    ws.rev.go.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), ks, s, k,
                      Boo.or.l(Ws.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), s, k), Ws.has(ks, s, k),
                        mode.words.has(m, Cd.Mode.words(l, Nil{}), s, k,
                          Boo.or.l(Mode.has(m, s, k), Ws.has(Cd.Mode.words(l, Nil{}), s, k), ref.mode.has(x, at, s, k, hx)))))))),
              hyz => Boo.or.case(Ref.has(y, s, k), W32.has(d, s, k),
                Boo.True(Bool.or(W32.has(d, s, k), Ws.has(next, s, k))), hyz,
                hy => Boo.or.r(W32.has(d, s, k), Ws.has(next, s, k),
                  instrs.words.has(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2, s, k,
                    Boo.or.r(Instrs.has(rest, s, k), Ws.has(ks2, s, k),
                      ws.rev.go.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), ks, s, k,
                        Boo.or.l(Ws.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), s, k), Ws.has(ks, s, k),
                          mode.words.has(m, Cd.Mode.words(l, Nil{}), s, k,
                            Boo.or.r(Mode.has(m, s, k), Ws.has(Cd.Mode.words(l, Nil{}), s, k),
                              mode.words.has(l, Nil{}, s, k, Boo.or.l(Mode.has(l, s, k), False{}, ref.mode.has(y, a2, s, k, hy)))))))))),
                hd => Boo.or.l(W32.has(d, s, k), Ws.has(next, s, k), hd))),
            hr => Boo.or.r(W32.has(d, s, k), Ws.has(next, s, k),
              instrs.words.has(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2, s, k, Boo.or.l(Instrs.has(rest, s, k), Ws.has(ks2, s, k), hr)))),
          hk => Boo.or.r(W32.has(d, s, k), Ws.has(next, s, k),
            instrs.words.has(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2, s, k,
              Boo.or.r(Instrs.has(rest, s, k), Ws.has(ks2, s, k),
                ws.rev.go.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), ks, s, k,
                  Boo.or.r(Ws.has(Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), s, k), Ws.has(ks, s, k), hk)))))))

def out.body.has(o: Cd.Out, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(o, s, k))) -> Boo.True(Body.has(Cd.Out.body(o, f, n), s, k)):
  match o:
    case Cd.Out{+cnt, _, +xs}:
      instrs.words.has(xs, U32.shln(cnt, 2n), Nil{}, s, k, Boo.or.l(Instrs.has(xs, s, k), False{}, h))

# Out combinators are monotone in their tail Out
# ----------------------------------------------

def out.ins.tail(o: Cd.Out, +i: Cd.Instr, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Cd.Out.ins(o, i), s, k)):
  match o:
    case Cd.Out{_, _, +xs}:
      Boo.or.r(Instr.has(i, s, k), Instrs.has(xs, s, k), h)

def out.ins.head(o: Cd.Out, +i: Cd.Instr, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Instr.has(i, s, k))) -> Boo.True(Out.has(Cd.Out.ins(o, i), s, k)):
  match o:
    case Cd.Out{_, _, +xs}:
      Boo.or.l(Instr.has(i, s, k), Instrs.has(xs, s, k), h)

def out.uses.keep(o: Cd.Out, +d: Nat, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Cd.Out.uses(o, d), s, k)):
  match o:
    case Cd.Out{_, _, _}:
      h

def put.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.tail(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, s, k, h)

def give.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Give(o, x, y, d, r), s, k)):
  out.uses.keep(Cd.Put(o, x, y, d, r), d, s, k, put.tail(o, x, y, d, r, s, k, h))

def test.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Test(o, x, y, m, r), s, k)):
  out.ins.tail(r, Cd.Instr{o, x, y, 0, Cd.Far(m, r)}, s, k, h)

def go.tail(+m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Go(m, r), s, k)):
  out.ins.tail(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(m, r)}, s, k, h)

def last.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.tail(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k, h)

def steps.tail(ss: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Steps.put(ss, h0, m, r), s, k)):
  match ss:
    case Nil{}:
      h
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      test.tail(o, x, y, m, Cd.Steps.put(rest, h0, m, r), s, k, steps.tail(rest, h0, m, r, s, k, h))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      test.tail(Ma.Op.no{o}, x, y, h0, Cd.Steps.put(rest, h0, m, r), s, k, steps.tail(rest, h0, m, r, s, k, h))

def calc.tail(c: Cd.Calc, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Calc.put(c, d, r), s, k)):
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.tail(o, x, y, d, r, s, k, h)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      give.tail(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), s, k, give.tail(p, Cd.Ref.local{d}, z, d, r, s, k, h))

def field.tail.non(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), s, k)):
  +cell = Cd.Load.put(x, i, d, r)
  test.tail(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), s, k,
    calc.tail(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell), s, k,
      go.tail(Cd.Out.count(r), cell, s, k, give.tail(Ma.Op.load{}, x, Cd.Num(i), d, r, s, k, h))))

def field.tail(sp: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Field.put(sp, i, x, d, r), s, k)):
  match sp:
    case Nt.Special.none{}:
      give.tail(Ma.Op.load{}, x, Cd.Num(i), d, r, s, k, h)
    case Nt.Special.zero{}:
      field.tail.non(Nt.Special.zero{}, i, x, d, r, s, k, h)
    case Nt.Special.succ{}:
      field.tail.non(Nt.Special.succ{}, i, x, d, r, s, k, h)
    case Nt.Special.wnil{}:
      field.tail.non(Nt.Special.wnil{}, i, x, d, r, s, k, h)
    case Nt.Special.wcon{}:
      field.tail.non(Nt.Special.wcon{}, i, x, d, r, s, k, h)
    case Nt.Special.u32{}:
      field.tail.non(Nt.Special.u32{}, i, x, d, r, s, k, h)

def pick.out.tail(b: Bool, +a: Cd.Out, +c: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  ha: Boo.True(Out.has(a, s, k)), hc: Boo.True(Out.has(c, s, k))) -> Boo.True(Out.has(Bool.pick(Cd.Out, b, a, c), s, k)):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def exp.put.tail(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)):
  match e:
    case Nt.Exp.loc{+i}:
      give.tail(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, s, k, hr)
    case Nt.Exp.imm{+w}:
      give.tail(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, s, k, hr)
    case Nt.Exp.reg{+i}:
      give.tail(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, s, k, hr)
    case Nt.Exp.load{+x, +i}:
      +o1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2)), s, k,
        give.tail(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, s, k, hr),
        pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2), s, k,
          give.tail(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, s, k, hr),
          exp.put.tail(x, t, t, o2, s, k, give.tail(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, s, k, hr))))
    case Nt.Exp.field{+f, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(f), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field.tail(Nt.Special.of(f), i, Cd.Exp.ref(x, False{}, t), d, r, s, k, hr)
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), s, k, ho, exp.put.tail(x, t, t, o, s, k, ho))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give.tail(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, s, k, hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), s, k, ho, exp.put.tail(y, u, u, o, s, k, ho))
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), s, k, hp, exp.put.tail(x, t, t, p, s, k, hp))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +hq = calc.tail(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, s, k, hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), s, k, hq, exp.put.tail(y, u, u, q, s, k, hq))
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), s, k, hp, exp.put.tail(x, t, t, p, s, k, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +hm = exp.put.tail(b, d, t, r, s, k, hr)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +hh = exp.put.tail(a, d, t, Cd.Go(Cd.Out.count(r), m), s, k, go.tail(Cd.Out.count(r), m, s, k, hm))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k, hh)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), s, k, hq, exp.put.tail(y, u, u, q, s, k, hq))
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), s, k, hp, exp.put.tail(x, t, t, p, s, k, hp))

def exp.need.tail(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)):
  pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), s, k, hr, exp.put.tail(e, t, t, r, s, k, hr))

def exps.need.tail(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Exps.need(es, t, r), s, k)):
  match es:
    case Nil{}:
      hr
    case Con{+e, +rest}:
      exp.need.tail(e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r), s, k,
        exps.need.tail(rest, Cd.Exp.next(e, False{}, t), r, s, k, hr))

def fields.put.tail(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Fields.put(es, i, t, r), s, k)):
  match es:
    case Nil{}:
      hr
    case Con{+x, Nil{}}:
      put.tail(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, s, k, hr)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put.tail(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r), s, k,
        fields.put.tail(rest, 2n+i, v, r, s, k, hr))

def cell.fields.two.other(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r))), s, k)):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  exp.need.tail(x, True{}, i, Cd.Exp.need(y, ok, u, o), s, k,
    exp.need.tail(y, ok, u, o, s, k,
      put.tail(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, s, k, hr)))

def cell.fields.tail.two(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r), s, k)):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      exp.need.tail(x, False{}, i, Cd.Exp.need(y, True{}, u, o2), s, k,
        exp.need.tail(y, True{}, u, o2, s, k,
          put.tail(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, s, k,
            put.tail(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, s, k, hr))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.con{}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.fun{}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.exp{}:
      cell.fields.two.other(x, y, i, r, s, k, hr)
    case Nt.Cell.frame{}:
      cell.fields.two.other(x, y, i, r, s, k, hr)

def cell.fields.nil(ty: Nt.Cell, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(ty, Nil{}, i, r) == r : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.one(ty: Nt.Cell, +x: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(ty, Con{x, Nil{}}, i, r) == Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)) : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.many(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(ty, Con{x, Con{y, Con{z, rest}}}, i, r) == Cd.Exps.need(Con{x, Con{y, Con{z, rest}}}, i, Cd.Fields.put(Con{x, Con{y, Con{z, rest}}}, 0n, i, r)) : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.tail(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Cell.fields(ty, es, i, r), s, k)):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, i, r), r, cell.fields.nil(ty, i, r)) : Boo.True(Out.has(_, s, k))
      hr
    case Con{+x, Nil{}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Con{x, Nil{}}, i, r), Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)), cell.fields.one(ty, x, i, r)) : Boo.True(Out.has(_, s, k))
      exps.need.tail(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), s, k, fields.put.tail(Con{x, Nil{}}, 0n, i, r, s, k, hr))
    case Con{+x, Con{+y, Nil{}}}:
      cell.fields.tail.two(ty, x, y, i, r, s, k, hr)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, Cd.Fields.put(es0, 0n, i, r)), cell.fields.many(ty, x, y, z, rest, i, r)) : Boo.True(Out.has(_, s, k))
      exps.need.tail(es0, i, Cd.Fields.put(es0, 0n, i, r), s, k, fields.put.tail(es0, 0n, i, r, s, k, hr))

def cell.put.tail(+ty: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Cell.put(ty, es, n, r), s, k)):
  cell.fields.tail(ty, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r), s, k,
    give.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r, s, k, hr))

def args.one.tail(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Args.one(one, x, i, t, r), s, k)):
  exp.need.tail(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), s, k,
    put.tail(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, s, k, hr))

def args.two.tail(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.tail(x, True{}, t, Cd.Exp.need(y, ok, u, o), s, k,
    exp.need.tail(y, ok, u, o, s, k, put.tail(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, s, k, hr)))

def call.put.tail(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Call.put(es, f, d, i, t, r), s, k)):
  match es:
    case Nil{}:
      out.uses.keep(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d, s, k,
        last.tail(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, s, k, hr))
    case Con{+x, Nil{}}:
      +o = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d)
      exp.need.tail(x, False{}, t, o, s, k,
        out.uses.keep(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d, s, k,
          last.tail(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      args.one.tail(Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r), s, k,
        call.put.tail(Con{y, Nil{}}, f, d, 1n+i, t, r, s, k, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      args.two.tail(Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), s, k,
        call.put.tail(Con{z, rest}, f, d, 2n+i, t, r, s, k, hr))

def jump.put.tail(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Jump.put(es, f, i, t, r), s, k)):
  match es:
    case Nil{}:
      last.tail(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, s, k, hr)
    case Con{+x, Nil{}}:
      exp.need.tail(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), s, k,
        last.tail(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, s, k, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.tail(y, False{}, u, o, s, k, last.tail(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      args.two.tail(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), s, k,
        jump.put.tail(Con{z, rest}, f, 2n+i, t, r, s, k, hr))

def goto.put.tail(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Goto.put(es, g, n, i, t, r), s, k)):
  match es:
    case Nil{}:
      exp.need.tail(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r), s, k,
        last.tail(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r, s, k, hr))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      exp.need.tail(g, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.tail(y, False{}, u, o, s, k, last.tail(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      args.one.tail(Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r), s, k,
        goto.put.tail(Con{y, Nil{}}, g, n, 1n+i, t, r, s, k, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      args.two.tail(Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), s, k,
        goto.put.tail(Con{z, rest}, g, n, 2n+i, t, r, s, k, hr))

def ins.code.tail(c: Nt.Ins, +n: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hr: Boo.True(Out.has(r, s, k))) -> Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)):
  match c:
    case Nt.Ins.let{+e, +d}:
      exp.put.tail(e, n, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.tail(d, 1n+n, r, s, k, hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      exp.need.tail(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k,
        exp.need.tail(y, ok, u, st, s, k,
          steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
            ins.code.tail(a, n, m, s, k, ins.code.tail(b, n, r, s, k, hr)))))
    case Nt.Ins.cell{+ty, +es, +d}:
      cell.put.tail(ty, es, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.tail(d, 1n+n, r, s, k, hr))
    case Nt.Ins.call{+u, +es, +d}:
      call.put.tail(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r), s, k,
        ins.code.tail(d, 1n+n, r, s, k, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hm = call.put.tail(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0, s, k,
        test.tail(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q), s, k,
          put.tail(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, s, k, ins.code.tail(d, 1n+n, r, s, k, hr))))
      exp.need.tail(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k,
        exp.need.tail(y, ok, u, st, s, k,
          steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
            exp.put.tail(a, n, n, Cd.Go(Cd.Out.count(q), m), s, k, go.tail(Cd.Out.count(q), m, s, k, hm)))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +o = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))
      exp.need.tail(a, False{}, n, Cd.Exp.need(e, True{}, u, o), s, k,
        exp.need.tail(e, True{}, u, o, s, k,
          put.tail(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r), s, k, ins.code.tail(d, n, r, s, k, hr))))
    case Nt.Ins.set{+i, +e, +d}:
      +o = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r))
      exp.need.tail(e, True{}, n, o, s, k,
        out.ins.tail(Cd.Ins.code(d, n, r), Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}, s, k,
          ins.code.tail(d, n, r, s, k, hr)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o1 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r))
      +o2 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1))
      exp.need.tail(a, True{}, n, Cd.Exp.need(x, ok, u, o2), s, k,
        exp.need.tail(x, ok, u, o2, s, k,
          give.tail(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1), s, k,
            exp.need.tail(e, True{}, 1n+n, o1, s, k,
              put.tail(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), s, k, ins.code.tail(d, n, r, s, k, hr))))))
    case Nt.Ins.grow{+e, +d}:
      +x = Cd.Exp.ref(e, False{}, n)
      +t : Nat = 1n+n
      +r1 = Cd.Ins.code(d, 1n+n, r)
      +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, n, r1)
      +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{16}, Cd.Ref.any{}, n, Cd.Reg.put(16, Cd.Local(t), Cd.Go(Cd.Out.count(r1), no)))
      +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(1, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(17, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(no), yes)))
      +g1 = Cd.Give(Ma.Op.sub{}, Cd.Local(t), Cd.Ref.reg{17}, 1n+t, ask)
      +g2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(yes), g1)
      +g3 = Cd.Test(Ma.Op.lt{}, Cd.Local(t), Cd.Const(65536, 0), Cd.Out.count(no), g2)
      +g4 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{16}, x, t, g3)
      +g5 = Cd.Test(Ma.Op.lt{}, x, Cd.Const(65536, 0), Cd.Out.count(no), g4)
      exp.need.tail(e, False{}, n, g5, s, k,
        test.tail(Ma.Op.lt{}, x, Cd.Const(65536, 0), Cd.Out.count(no), g4, s, k,
          give.tail(Ma.Op.add{}, Cd.Ref.reg{16}, x, t, g3, s, k,
            test.tail(Ma.Op.lt{}, Cd.Local(t), Cd.Const(65536, 0), Cd.Out.count(no), g2, s, k,
              test.tail(Ma.Op.lt{}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(yes), g1, s, k,
                give.tail(Ma.Op.sub{}, Cd.Local(t), Cd.Ref.reg{17}, 1n+t, ask, s, k,
                  out.ins.tail(Cd.Reg.put(17, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(no), yes)), Cd.Instr{Ma.Op.host{}, Cd.Const(1, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}, s, k,
                    out.ins.tail(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(no), yes), Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{17}}, s, k,
                      test.tail(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{17}, Cd.Local(t), Cd.Out.count(no), yes, s, k,
                        give.tail(Ma.Op.move{}, Cd.Ref.reg{16}, Cd.Ref.any{}, n, Cd.Reg.put(16, Cd.Local(t), Cd.Go(Cd.Out.count(r1), no)), s, k,
                          out.ins.tail(Cd.Go(Cd.Out.count(r1), no), Cd.Instr{Ma.Op.set{}, Cd.Local(t), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, s, k,
                            go.tail(Cd.Out.count(r1), no, s, k,
                              give.tail(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, n, r1, s, k, ins.code.tail(d, 1n+n, r, s, k, hr))))))))))))))
    case Nt.Ins.flat_get{+e, +d}:
      +o = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r))
      exp.need.tail(e, True{}, n, o, s, k,
        give.tail(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.tail(d, 1n+n, r, s, k, hr)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))
      exp.need.tail(a, True{}, n, Cd.Exp.need(e, ok, u, o), s, k,
        exp.need.tail(e, ok, u, o, s, k,
          put.tail(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r), s, k, ins.code.tail(d, n, r, s, k, hr))))
    case Nt.Ins.flat_grow{+e, +d}:
      +x = Cd.Exp.ref(e, False{}, n)
      +t : Nat = 1n+n
      +r1 = Cd.Ins.code(d, 1n+n, r)
      +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, n, r1)
      +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{18}, Cd.Ref.any{}, n, Cd.Reg.put(18, Cd.Local(t), Cd.Go(Cd.Out.count(r1), no)))
      +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(2, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(19, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(no), yes)))
      +g1 = Cd.Give(Ma.Op.sub{}, Cd.Local(t), Cd.Ref.reg{19}, 1n+t, ask)
      +g2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(yes), g1)
      +g3 = Cd.Test(Ma.Op.lt{}, Cd.Local(t), Cd.Const(65536, 0), Cd.Out.count(no), g2)
      +g4 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{18}, x, t, g3)
      +g5 = Cd.Test(Ma.Op.lt{}, x, Cd.Const(65536, 0), Cd.Out.count(no), g4)
      exp.need.tail(e, False{}, n, g5, s, k,
        test.tail(Ma.Op.lt{}, x, Cd.Const(65536, 0), Cd.Out.count(no), g4, s, k,
          give.tail(Ma.Op.add{}, Cd.Ref.reg{18}, x, t, g3, s, k,
            test.tail(Ma.Op.lt{}, Cd.Local(t), Cd.Const(65536, 0), Cd.Out.count(no), g2, s, k,
              test.tail(Ma.Op.lt{}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(yes), g1, s, k,
                give.tail(Ma.Op.sub{}, Cd.Local(t), Cd.Ref.reg{19}, 1n+t, ask, s, k,
                  out.ins.tail(Cd.Reg.put(19, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(no), yes)), Cd.Instr{Ma.Op.host{}, Cd.Const(2, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}, s, k,
                    out.ins.tail(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(no), yes), Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{19}}, s, k,
                      test.tail(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{19}, Cd.Local(t), Cd.Out.count(no), yes, s, k,
                        give.tail(Ma.Op.move{}, Cd.Ref.reg{18}, Cd.Ref.any{}, n, Cd.Reg.put(18, Cd.Local(t), Cd.Go(Cd.Out.count(r1), no)), s, k,
                          out.ins.tail(Cd.Go(Cd.Out.count(r1), no), Cd.Instr{Ma.Op.set{}, Cd.Local(t), Cd.Ref.any{}, 0, Cd.Word32.k{18}}, s, k,
                            go.tail(Cd.Out.count(r1), no, s, k,
                              give.tail(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, n, r1, s, k, ins.code.tail(d, 1n+n, r, s, k, hr))))))))))))))
    case Nt.Ins.jump{+f, +es}:
      jump.put.tail(es, Cd.Word32.fn{f}, 0n, n, r, s, k, hr)
    case Nt.Ins.goto{+e, +es}:
      goto.put.tail(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, s, k, hr)
    case Nt.Ins.ret{+e}:
      exp.need.tail(e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r), s, k,
        put.tail(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, s, k, hr))
    case Nt.Ins.trap{}:
      out.ins.tail(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, s, k, hr)

# Forward preservation: Fun.Funs.has -> Bodies.homes
# --------------------------------------------------

def wd.ref.has(w: Nt.Wd, +s: Nt.Side, +k: Fun.Name(),
  hw: Boo.True(Fun.Wd.has(w, s, k))) -> Boo.True(Ref.has(Cd.Wd.ref(w), s, k)):
  match w:
    case Nt.Wd.fun{+f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.exp{+f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.hdr{_, +f}:
      Boo.or.l(Fun.Fn.is(f, s, k), False{}, hw)
    case Nt.Wd.ptr{_, _, _, _}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.ctor{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.odd{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.lab{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.rfl{}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.opq{}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.nil{}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.nat{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.word{_, _}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.flat{_, _}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.u32{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.none{}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.fwd{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.adr{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.num{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.slot{_, _}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.arr{_, _, _, _}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)
    case Nt.Wd.raw{_}:
      K.ff(Boo.True(Ref.has(Cd.Wd.ref(w), s, k)), hw)

def put.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), hx))

def put.y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: Boo.True(Ref.has(y, s, k))) -> Boo.True(Out.has(Cd.Put(o, x, y, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), Boo.or.l(Ref.has(y, s, k), False{}, hy)))

def give.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Give(o, x, y, d, r), s, k)):
  out.uses.keep(Cd.Put(o, x, y, d, r), d, s, k, put.x(o, x, y, d, r, s, k, hx))

def last.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), hx))

def last.y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: Boo.True(Ref.has(y, s, k))) -> Boo.True(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), Boo.or.l(Ref.has(y, s, k), W32.has(d, s, k), hy)))

def last.d(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hd: Boo.True(W32.has(d, s, k))) -> Boo.True(Out.has(Cd.Last(o, x, y, i, d, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, s, k,
    Boo.or.r(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), W32.has(d, s, k)), Boo.or.r(Ref.has(y, s, k), W32.has(d, s, k), hd)))

def test.x(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Test(o, x, y, m, r), s, k)):
  out.ins.head(r, Cd.Instr{o, x, y, 0, Cd.Far(m, r)}, s, k,
    Boo.or.l(Ref.has(x, s, k), Bool.or(Ref.has(y, s, k), False{}), hx))

def steps.join.r(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hy: Boo.True(Out.has(Cd.Steps.put(ys, h0, m, r), s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Steps.join(xs, ys), h0, m, r), s, k)):
  match xs:
    case Nil{}:
      hy
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      test.tail(o, x, y, m, Cd.Steps.put(Cd.Steps.join(rest, ys), h0, m, r), s, k, steps.join.r(rest, ys, h0, m, r, s, k, hy))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      test.tail(Ma.Op.no{o}, x, y, h0, Cd.Steps.put(Cd.Steps.join(rest, ys), h0, m, r), s, k, steps.join.r(rest, ys, h0, m, r, s, k, hy))

def pick.steps.x(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  ha: Boo.True(Out.has(Cd.Steps.put(xs, h0, m, r), s, k)), hb: Boo.True(Out.has(Cd.Steps.put(ys, h0, m, r), s, k))) ->
  Boo.True(Out.has(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b, xs, ys), h0, m, r), s, k)):
  match b:
    case True{}:
      ha
    case False{}:
      hb

def count.is.x(n: Nat, +x: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Count.is(n, x), h0, m, r), s, k)):
  match n:
    case 0n:
      test.x(Ma.Op.high{}, x, Cd.Const(63, 16), m, r, s, k, hx)
    case 1n+(+p):
      pick.steps.x(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}],
        Cd.Never(x), h0, m, r, s, k,
        test.x(Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p))), m, r, s, k, hx),
        test.x(Ma.Op.lt{}, x, Cd.Zero(), m, r, s, k, hx))

def cell.is.x(n: Nat, +j: Fun.Name(), +x: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Cell.is(n, j, x), h0, m, r), s, k)):
  match n:
    case 0n:
      test.x(Ma.Op.eq{}, x, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{j, 16}}, m, r, s, k, hx)
    case 1n+(+p):
      pick.steps.x(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{j, U32.or(32, U32.from_nat(1n+p))}}}],
        Cd.Never(x), h0, m, r, s, k,
        test.x(Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{j, U32.or(32, U32.from_nat(1n+p))}}, m, r, s, k, hx),
        test.x(Ma.Op.lt{}, x, Cd.Zero(), m, r, s, k, hx))

def pick.step.tail(b: Bool, +s1: Cd.Step, +s2: Cd.Step, +rest: List<&2, Cd.Step>, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  h1: Boo.True(Out.has(Cd.Steps.put(Con{s1, rest}, h0, m, r), s, k)), h2: Boo.True(Out.has(Cd.Steps.put(Con{s2, rest}, h0, m, r), s, k))) ->
  Boo.True(Out.has(Cd.Steps.put(Con{Bool.pick(Cd.Step, b, s1, s2), rest}, h0, m, r), s, k)):
  match b:
    case True{}:
      h1
    case False{}:
      h2

def fields.is.x.non(+s0: Nt.Special, +n: Nat, +x: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: Boo.True(Ref.has(x, s, k))) ->
  Boo.True(Out.has(Cd.Steps.put(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}, h0, m, r), s, k)):
  pick.step.tail(Nat.is_eq(Cd.Special.count(s0), n),
    Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()},
    Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()},
    Cd.Count.is(n, x), h0, m, r, s, k,
    test.x(Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed(), h0, Cd.Steps.put(Cd.Count.is(n, x), h0, m, r), s, k, hx),
    test.x(Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed(), m, Cd.Steps.put(Cd.Count.is(n, x), h0, m, r), s, k, hx))

def fields.is.x(sp: Nt.Special, +n: Nat, +x: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  +hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Fields.is(sp, n, x), h0, m, r), s, k)):
  match sp:
    case Nt.Special.none{}:
      count.is.x(n, x, h0, m, r, s, k, hx)
    case Nt.Special.zero{}:
      fields.is.x.non(Nt.Special.zero{}, n, x, h0, m, r, s, k, hx)
    case Nt.Special.succ{}:
      fields.is.x.non(Nt.Special.succ{}, n, x, h0, m, r, s, k, hx)
    case Nt.Special.wnil{}:
      fields.is.x.non(Nt.Special.wnil{}, n, x, h0, m, r, s, k, hx)
    case Nt.Special.wcon{}:
      fields.is.x.non(Nt.Special.wcon{}, n, x, h0, m, r, s, k, hx)
    case Nt.Special.u32{}:
      fields.is.x.non(Nt.Special.u32{}, n, x, h0, m, r, s, k, hx)

def rel.steps.x(rl: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Rel.steps(rl, x, y), h0, m, r), s, k)):
  match rl:
    case Nt.Rel.eq{}:
      test.x(Ma.Op.eq{}, x, y, m, r, s, k, hx)
    case Nt.Rel.lt{}:
      test.x(Ma.Op.lt{}, x, y, m, r, s, k, hx)
    case Nt.Rel.bit{}:
      test.x(Ma.Op.low{}, x, Cd.Const(1, 1), m, r, s, k, hx)

def test.steps.x(op: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, +h0: U32, +m: U32, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Ref.has(x, s, k))) -> Boo.True(Out.has(Cd.Steps.put(Cd.Test.steps(op, x, y), h0, m, r), s, k)):
  match op:
    case Nt.Test.eq{}:
      test.x(Ma.Op.eq{}, x, y, m, r, s, k, hx)
    case Nt.Test.lt{}:
      test.x(Ma.Op.lt{}, x, y, m, r, s, k, hx)
    case Nt.Test.is_ctor{}:
      test.x(Ma.Op.kind{}, x, Cd.Kinds(Wo.Kind.nat(), 33554416), m, r, s, k, hx)
    case Nt.Test.ctor{+j}:
      steps.join.r(Cd.Special.is(Nt.Special.of(j), x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(j)}], h0, m, r, s, k,
        test.x(Ma.Op.kind{}, x, Cd.Label(j), m, r, s, k, hx))
    case Nt.Test.count{+j, +n}:
      fields.is.x(Nt.Special.of(j), n, x, h0, m, r, s, k, hx)
    case Nt.Test.exact{+j, +n}:
      steps.join.r(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(j)), n), Cd.Special.is(Nt.Special.of(j), x), Nil{}),
        Cd.Cell.is(n, j, x), h0, m, r, s, k, cell.is.x(n, j, x, h0, m, r, s, k, hx))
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
      rel.steps.x(rl, x, y, h0, m, r, s, k, hx)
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
  he: Boo.True(Fun.Exp.has(e, s, k))) -> Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)):
  match e:
    case Nt.Exp.imm{+w}:
      give.x(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, s, k, wd.ref.has(w, s, k, he))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +hh : Boo.True(Out.has(h, s, k)) =
        Boo.or.case(Fun.Exp.has(a, s, k), Fun.Exp.has(b, s, k), Boo.True(Out.has(h, s, k)), he,
          ha => exp.put.has(a, d, t, Cd.Go(Cd.Out.count(r), m), s, k, ha),
          hb => exp.put.tail(a, d, t, Cd.Go(Cd.Out.count(r), m), s, k, go.tail(Cd.Out.count(r), m, s, k, exp.put.has(b, d, t, r, s, k, hb))))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k, hh)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), s, k, hq, exp.put.tail(y, u, u, q, s, k, hq))
      pick.out.tail(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), s, k, hp, exp.put.tail(x, t, t, p, s, k, hp))
    case Nt.Exp.loc{_}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.reg{_}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.load{_, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.field{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.byte{_, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)
    case Nt.Exp.op{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.put(e, d, t, r), s, k)), he)

def exp.need.has(e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  he: Boo.True(Fun.Exp.has(e, s, k)),
  href: Boo.True(Ref.has(Cd.Exp.ref(e, ok, t), s, k)) -> Boo.True(Out.has(r, s, k))) ->
  Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)):
  match e:
    case Nt.Exp.imm{+w}:
      href(wd.ref.has(w, s, k, he))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      exp.put.has(Nt.Exp.if{op, x, y, a, b}, t, t, r, s, k, he)
    case Nt.Exp.loc{_}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.reg{_}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.load{_, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.field{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.byte{_, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)
    case Nt.Exp.op{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(e, ok, t, r), s, k)), he)

def args.one.has(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hx: Boo.True(Fun.Exp.has(x, s, k))) -> Boo.True(Out.has(Cd.Args.one(one, x, i, t, r), s, k)):
  exp.need.has(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), s, k, hx,
    hr => put.x(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, s, k, hr))

def args.two.has(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hxy: Boo.True(Bool.or(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k)))) -> Boo.True(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), Boo.True(Out.has(Cd.Args.two(two, x, y, i, t, r), s, k)), hxy,
    hx => exp.need.has(x, True{}, t, Cd.Exp.need(y, ok, u, o), s, k, hx,
      hr => exp.need.tail(y, ok, u, o, s, k, put.x(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, s, k, hr))),
    hy => exp.need.tail(x, True{}, t, Cd.Exp.need(y, ok, u, o), s, k,
      exp.need.has(y, ok, u, o, s, k, hy, hr => put.y(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, s, k, hr))))

def or.case.type(a: Bool, -b: Bool, -G: Type, h: Boo.True(Bool.or(a, b)), fa: Boo.True(a) -> G, fb: Boo.True(b) -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def exps.fields.any(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +r2: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k)),
  hlift: Boo.True(Out.has(Cd.Fields.put(es, i, t, r), s, k)) -> Boo.True(Out.has(r2, s, k))) ->
  Boo.True(Out.has(Cd.Exps.need(es, t, r2), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Out.has(r2, s, k)), hes)
    case Con{+x, Nil{}}:
      +hx : Boo.True(Fun.Exp.has(x, s, k)) =
        Boo.or.case(Fun.Exp.has(x, s, k), False{}, Boo.True(Fun.Exp.has(x, s, k)), hes, a => a, f => K.ff(Boo.True(Fun.Exp.has(x, s, k)), f))
      exp.need.has(x, False{}, t, r2, s, k, hx,
        hr => hlift(put.x(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, s, k, hr)))
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +fp = Cd.Fields.put(rest, 2n+i, v, r)
      or.case.type(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), Fun.Exps.has(rest, s, k)),
        @f: (Boo.True(Out.has(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp), s, k)) -> Boo.True(Out.has(r2, s, k))) -> Boo.True(Out.has(Cd.Exp.need(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Exps.need(rest, v, r2))), s, k)), hes,
        hx => f => exp.need.has(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Exps.need(rest, v, r2)), s, k, hx,
          hr => exp.need.tail(y, False{}, u, Cd.Exps.need(rest, v, r2), s, k,
            exps.need.tail(rest, v, r2, s, k, f(put.x(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp, s, k, hr))))),
        hyr => or.case.type(Fun.Exp.has(y, s, k), Fun.Exps.has(rest, s, k),
          @f: (Boo.True(Out.has(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp), s, k)) -> Boo.True(Out.has(r2, s, k))) -> Boo.True(Out.has(Cd.Exp.need(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Exps.need(rest, v, r2))), s, k)), hyr,
          hy => f => exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Exps.need(rest, v, r2)), s, k,
            exp.need.has(y, False{}, u, Cd.Exps.need(rest, v, r2), s, k, hy,
              hr => exps.need.tail(rest, v, r2, s, k, f(put.y(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp, s, k, hr))))),
          hrest => f => exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Exps.need(rest, v, r2)), s, k,
            exp.need.tail(y, False{}, u, Cd.Exps.need(rest, v, r2), s, k,
              exps.fields.any(rest, 2n+i, v, r, r2, s, k, hrest,
                h => f(put.tail(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, fp, s, k, h)))))))(hlift)

def cell.fields.has.other(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(Con{x, Con{y, Nil{}}}, s, k))) ->
  Boo.True(Out.has(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r))), s, k)):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), False{}),
    Boo.True(Out.has(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, ok, u, o)), s, k)), hes,
    hx => exp.need.has(x, True{}, i, Cd.Exp.need(y, ok, u, o), s, k, hx,
      hr => exp.need.tail(y, ok, u, o, s, k, put.x(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, s, k, hr))),
    hy0 => exp.need.tail(x, True{}, i, Cd.Exp.need(y, ok, u, o), s, k,
      exp.need.has(y, ok, u, o, s, k,
        Boo.or.case(Fun.Exp.has(y, s, k), False{}, Boo.True(Fun.Exp.has(y, s, k)), hy0, a => a, f => K.ff(Boo.True(Fun.Exp.has(y, s, k)), f)),
        hr => put.y(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, s, k, hr))))

def cell.fields.has.two(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(Con{x, Con{y, Nil{}}}, s, k))) -> Boo.True(Out.has(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r), s, k)):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), False{}),
        Boo.True(Out.has(Cd.Exp.need(x, False{}, i, Cd.Exp.need(y, True{}, u, o2)), s, k)), hes,
        hx => exp.need.has(x, False{}, i, Cd.Exp.need(y, True{}, u, o2), s, k, hx,
          hr => exp.need.tail(y, True{}, u, o2, s, k,
            put.tail(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, s, k,
              put.y(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, s, k, hr)))),
        hy0 => exp.need.tail(x, False{}, i, Cd.Exp.need(y, True{}, u, o2), s, k,
          exp.need.has(y, True{}, u, o2, s, k,
            Boo.or.case(Fun.Exp.has(y, s, k), False{}, Boo.True(Fun.Exp.has(y, s, k)), hy0, a => a, f => K.ff(Boo.True(Fun.Exp.has(y, s, k)), f)),
            hr => put.x(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, s, k, hr))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.ctor{_, _}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.con{}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.fun{}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.exp{}:
      cell.fields.has.other(x, y, i, r, s, k, hes)
    case Nt.Cell.frame{}:
      cell.fields.has.other(x, y, i, r, s, k, hes)

def cell.fields.has(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Out.has(Cd.Cell.fields(ty, es, i, r), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Out.has(Cd.Cell.fields(ty, Nil{}, i, r), s, k)), hes)
    case Con{+x, Nil{}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Con{x, Nil{}}, i, r), Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)), cell.fields.one(ty, x, i, r)) : Boo.True(Out.has(_, s, k))
      exps.fields.any(Con{x, Nil{}}, 0n, i, r, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), s, k, hes, h => h)
    case Con{+x, Con{+y, Nil{}}}:
      cell.fields.has.two(ty, x, y, i, r, s, k, hes)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, Cd.Fields.put(es0, 0n, i, r)), cell.fields.many(ty, x, y, z, rest, i, r)) : Boo.True(Out.has(_, s, k))
      exps.fields.any(es0, 0n, i, r, Cd.Fields.put(es0, 0n, i, r), s, k, hes, h => h)

def cell.put.has(+ty: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Out.has(Cd.Cell.put(ty, es, n, r), s, k)):
  cell.fields.has(ty, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r), s, k, hes)

def jump.put.fn(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hf: Boo.True(W32.has(f, s, k))) -> Boo.True(Out.has(Cd.Jump.put(es, f, i, t, r), s, k)):
  match es:
    case Nil{}:
      last.d(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, s, k, hf)
    case Con{+x, Nil{}}:
      exp.need.tail(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), s, k,
        last.d(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, s, k, hf))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.tail(y, False{}, u, o, s, k, last.d(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hf)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      args.two.tail(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), s, k,
        jump.put.fn(Con{z, rest}, f, 2n+i, t, r, s, k, hf))

def jump.put.es(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Out.has(Cd.Jump.put(es, f, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Out.has(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r), s, k)), hes)
    case Con{+x, Nil{}}:
      +hx : Boo.True(Fun.Exp.has(x, s, k)) =
        Boo.or.case(Fun.Exp.has(x, s, k), False{}, Boo.True(Fun.Exp.has(x, s, k)), hes, a => a, e => K.ff(Boo.True(Fun.Exp.has(x, s, k)), e))
      exp.need.has(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), s, k, hx,
        hr => last.x(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, s, k, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), False{}),
        Boo.True(Out.has(Cd.Exp.need(x, False{}, t, Cd.Exp.need(y, False{}, u, o)), s, k)), hes,
        hx => exp.need.has(x, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k, hx,
          hr => exp.need.tail(y, False{}, u, o, s, k, last.x(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hr))),
        hy0 => exp.need.tail(x, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
          exp.need.has(y, False{}, u, o, s, k,
            Boo.or.case(Fun.Exp.has(y, s, k), False{}, Boo.True(Fun.Exp.has(y, s, k)), hy0, a => a, e => K.ff(Boo.True(Fun.Exp.has(y, s, k)), e)),
            hr => last.y(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, s, k, hr))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +next = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k)),
        Boo.True(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k)), hes,
        hx => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hx)),
        hyr => Boo.or.case(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k),
          Boo.True(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k)), hyr,
          hy => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hy)),
          hrest => args.two.tail(Ma.Op.arg_two{}, x, y, i, t, next, s, k, jump.put.es(Con{z, rest}, f, 2n+i, t, r, s, k, hrest))))

def goto.put.es(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Out.has(Cd.Goto.put(es, g, n, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Out.has(Cd.Exp.need(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)), s, k)), hes)
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      +hy : Boo.True(Fun.Exp.has(y, s, k)) =
        Boo.or.case(Fun.Exp.has(y, s, k), False{}, Boo.True(Fun.Exp.has(y, s, k)), hes, a => a, e => K.ff(Boo.True(Fun.Exp.has(y, s, k)), e))
      exp.need.tail(g, False{}, t, Cd.Exp.need(y, False{}, u, o), s, k,
        exp.need.has(y, False{}, u, o, s, k, hy, hr => last.y(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +next = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exps.has(Con{y, Nil{}}, s, k),
        Boo.True(Out.has(Cd.Args.one(Ma.Op.arg{}, x, i, t, next), s, k)), hes,
        hx => args.one.has(Ma.Op.arg{}, x, i, t, next, s, k, hx),
        hy => args.one.tail(Ma.Op.arg{}, x, i, t, next, s, k, goto.put.es(Con{y, Nil{}}, g, n, 1n+i, t, r, s, k, hy)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +next = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k)),
        Boo.True(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k)), hes,
        hx => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hx)),
        hyr => Boo.or.case(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k),
          Boo.True(Out.has(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, next), s, k)), hyr,
          hy => args.two.has(Ma.Op.arg_two{}, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hy)),
          hrest => args.two.tail(Ma.Op.arg_two{}, x, y, i, t, next, s, k, goto.put.es(Con{z, rest}, g, n, 2n+i, t, r, s, k, hrest))))

def call.put.es(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hes: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Out.has(Cd.Call.put(es, f, d, i, t, r), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Out.has(Cd.Out.uses(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d), s, k)), hes)
    case Con{+x, Nil{}}:
      +o = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d)
      +hx : Boo.True(Fun.Exp.has(x, s, k)) =
        Boo.or.case(Fun.Exp.has(x, s, k), False{}, Boo.True(Fun.Exp.has(x, s, k)), hes, a => a, e => K.ff(Boo.True(Fun.Exp.has(x, s, k)), e))
      exp.need.has(x, False{}, t, o, s, k, hx,
        hr => out.uses.keep(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d, s, k,
          last.x(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, s, k, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +next = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Fun.Exps.has(Con{y, Nil{}}, s, k),
        Boo.True(Out.has(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, next), s, k)), hes,
        hx => args.one.has(Ma.Op.call_arg{}, x, i, t, next, s, k, hx),
        hy => args.one.tail(Ma.Op.call_arg{}, x, i, t, next, s, k, call.put.es(Con{y, Nil{}}, f, d, 1n+i, t, r, s, k, hy)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +next = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k)),
        Boo.True(Out.has(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, next), s, k)), hes,
        hx => args.two.has(Ma.Op.call_arg_two{}, x, y, i, t, next, s, k, Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hx)),
        hyr => Boo.or.case(Fun.Exp.has(y, s, k), Fun.Exps.has(Con{z, rest}, s, k),
          Boo.True(Out.has(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, next), s, k)), hyr,
          hy => args.two.has(Ma.Op.call_arg_two{}, x, y, i, t, next, s, k, Boo.or.r(Fun.Exp.has(x, s, k), Fun.Exp.has(y, s, k), hy)),
          hrest => args.two.tail(Ma.Op.call_arg_two{}, x, y, i, t, next, s, k, call.put.es(Con{z, rest}, f, d, 2n+i, t, r, s, k, hrest))))

def ins.code.has(c: Nt.Ins, +n: Nat, +r: Cd.Out, +s: Nt.Side, +k: Fun.Name(),
  hc: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)):
  match c:
    case Nt.Ins.let{+e, +d}:
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Ins.has(d, s, k),
        Boo.True(Out.has(Cd.Exp.put(e, n, n, Cd.Ins.code(d, 1n+n, r)), s, k)), hc,
        he => exp.put.has(e, n, n, Cd.Ins.code(d, 1n+n, r), s, k, he),
        hd => exp.put.tail(e, n, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Ins.has(a, s, k), Fun.Ins.has(b, s, k)),
        Boo.True(Out.has(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, ok, u, st)), s, k)), hc,
        hx => exp.need.has(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k, hx,
          hr => exp.need.tail(y, ok, u, st, s, k,
            test.steps.x(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h, s, k, hr))),
        hab => exp.need.tail(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k,
          exp.need.tail(y, ok, u, st, s, k,
            steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
              Boo.or.case(Fun.Ins.has(a, s, k), Fun.Ins.has(b, s, k), Boo.True(Out.has(h, s, k)), hab,
                ha => ins.code.has(a, n, m, s, k, ha),
                hb => ins.code.tail(a, n, m, s, k, ins.code.has(b, n, r, s, k, hb)))))))
    case Nt.Ins.cell{+ty, +es, +d}:
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k),
        Boo.True(Out.has(Cd.Cell.put(ty, es, n, Cd.Ins.code(d, 1n+n, r)), s, k)), hc,
        hes => cell.put.has(ty, es, n, Cd.Ins.code(d, 1n+n, r), s, k, hes),
        hd => cell.put.tail(ty, es, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.call{+u, +es, +d}:
      +fref : Cd.Ref = Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k),
        Boo.True(Out.has(Cd.Call.put(es, fref, n, 0n, n, Cd.Ins.code(d, 1n+n, r)), s, k)), hc,
        hes => call.put.es(es, fref, n, 0n, n, Cd.Ins.code(d, 1n+n, r), s, k, hes),
        hd => call.put.tail(es, fref, n, 0n, n, Cd.Ins.code(d, 1n+n, r), s, k, ins.code.has(d, 1n+n, r, s, k, hd)))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +fref : Cd.Ref = Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}
      +m = Cd.Call.put(es, fref, n, 0n, n, m0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hm : Boo.True(Out.has(m, s, k)) =
        Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(d, s, k), Boo.True(Out.has(m, s, k)), hc,
          hes => call.put.es(es, fref, n, 0n, n, m0, s, k, hes),
          hd => call.put.tail(es, fref, n, 0n, n, m0, s, k,
            test.tail(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q), s, k,
              put.tail(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, s, k, ins.code.has(d, 1n+n, r, s, k, hd)))))
      exp.need.tail(x, True{}, n, Cd.Exp.need(y, ok, u, st), s, k,
        exp.need.tail(y, ok, u, st, s, k,
          steps.tail(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, s, k,
            exp.put.tail(a, n, n, Cd.Go(Cd.Out.count(q), m), s, k, go.tail(Cd.Out.count(q), m, s, k, hm)))))
    case Nt.Ins.jump{+f, +es}:
      Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k),
        Boo.True(Out.has(Cd.Jump.put(es, Cd.Word32.fn{f}, 0n, n, r), s, k)), hc,
        hf => jump.put.fn(es, Cd.Word32.fn{f}, 0n, n, r, s, k, hf),
        hes => jump.put.es(es, Cd.Word32.fn{f}, 0n, n, r, s, k, hes))
    case Nt.Ins.goto{+e, +es}:
      goto.put.es(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, s, k, hc)
    case Nt.Ins.store{_, _, _, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.set{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.put{_, _, _, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.grow{_, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_get{_, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_set{_, _, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.flat_grow{_, _}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.ret{_}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)
    case Nt.Ins.trap{}:
      K.ff(Boo.True(Out.has(Cd.Ins.code(c, n, r), s, k)), hc)

def fun.body.has(f: Nt.Fun, +s: Nt.Side, +k: Fun.Name(),
  hf: Boo.True(Fun.Fun.has(f, s, k))) -> Boo.True(Body.has(Cd.Fun.body(f), s, k)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.body.has(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, s, k, ins.code.has(c, n, Cd.Out{0, n, Nil{}}, s, k, hf))

def funs.bodies.has(fs: List<&2, Nt.Fun>, +bs: List<&2, Cd.Body>, +s: Nt.Side, +k: Fun.Name(),
  hfs: Boo.True(Fun.Funs.has(fs, s, k))) -> Boo.True(Bodies.has(Sb.Funs.bodies(fs, bs), s, k)):
  match fs:
    case Nil{}:
      K.ff(Boo.True(Bodies.has(bs, s, k)), hfs)
    case Con{+f, +rest}:
      Boo.or.case(Fun.Fun.has(f, s, k), Fun.Funs.has(rest, s, k),
        Boo.True(Bool.or(Body.has(Cd.Fun.body(f), s, k), Bodies.has(Sb.Funs.bodies(rest, bs), s, k))), hfs,
        h1 => Boo.or.l(Body.has(Cd.Fun.body(f), s, k), Bodies.has(Sb.Funs.bodies(rest, bs), s, k), fun.body.has(f, s, k, h1)),
        h2 => Boo.or.r(Body.has(Cd.Fun.body(f), s, k), Bodies.has(Sb.Funs.bodies(rest, bs), s, k), funs.bodies.has(rest, bs, s, k, h2)))

def bodies.has.tail(fs: List<&2, Nt.Fun>, +bs: List<&2, Cd.Body>, +s: Nt.Side, +k: Fun.Name(),
  hbs: Boo.True(Bodies.has(bs, s, k))) -> Boo.True(Bodies.has(Sb.Funs.bodies(fs, bs), s, k)):
  match fs:
    case Nil{}:
      hbs
    case Con{+f, +rest}:
      Boo.or.r(Body.has(Cd.Fun.body(f), s, k), Bodies.has(Sb.Funs.bodies(rest, bs), s, k), bodies.has.tail(rest, bs, s, k, hbs))

# LAW: any def home named by fs appears in Bodies.homes(Funs.bodies(fs, bs), r)
def funs.homes.has(+fs: List<&2, Nt.Fun>, +bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(),
  hfs: Boo.True(Fun.Funs.has(fs, s, k))) -> Boo.True(Bp.Homes.has(Sb.Bodies.homes(Sb.Funs.bodies(fs, bs), r), Nt.Home.def{s, k})):
  bodies.homes.has(Sb.Funs.bodies(fs, bs), r, s, k, funs.bodies.has(fs, bs, s, k, hfs))

# LAW: any def home named by the tail bs appears in Bodies.homes(Funs.bodies(fs, bs), r)
def start.homes.has(+rt: List<&2, Nt.Fun>, +st: List<&2, Nt.Fun>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(),
  hst: Boo.True(Fun.Funs.has(st, s, k))) -> Boo.True(Bp.Homes.has(Sb.Bodies.homes(Sb.Funs.bodies(rt, Sb.Funs.bodies(st, Nil{})), r), Nt.Home.def{s, k})):
  bodies.homes.has(Sb.Funs.bodies(rt, Sb.Funs.bodies(st, Nil{})), r, s, k,
    bodies.has.tail(rt, Sb.Funs.bodies(st, Nil{}), s, k, funs.bodies.has(st, Nil{}, s, k, hst)))

