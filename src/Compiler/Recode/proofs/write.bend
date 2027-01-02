# recode: the old code writes an element
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./eq.bend as Q
import ./run.bend as Rn
import ./step.bend as St
import ./ins.bend as In
import ./is.bend as Is
import ./state.bend as Sa
import ./next.bend as Nx
import ./wrap.bend as Wr
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The old code reads the element that it writes over
# --------------------------------------------------

def wait(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), +v0: Fl.Atom, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +q: Sa.Vals4, +inv: Kn.Inv(ls, m, ks, e, g), +nw: Sa.New(q, Some{v0}, a, x, g), +od: Sa.Old(q, n, s, i, l, e), +f1: Fl.Code, +y: U32, +o: Fl.Val, +r: {Sa.Lookv(q, y) == Some{o} : E.Mv()}, +h: K.Yes(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, f1, Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)), r0: Sa.Out(Some{v0}, True{}, q, d, f1, Rc.Levels.add(zs, Some{z}), 1n+z, ks, Fl.Val.snoc(e, o), g, F, t)) -> Rn.Seg(p, Wr.Found(Sa.Lookv(q, y), c, c0, e, F), t):
  %Equal.sym(E.Mv(), Sa.Lookv(q, y), Some{o}, r) : Rn.Seg(p, Wr.Found(_, c, c0, e, F), t)
  ihc(Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, f1, Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks, Fl.Val.snoc(e, o), g, F, t, h, (q, (Kn.inv.old(None{}, o, ls, m, ks, e, g, inv, Unit{}), (nw, (Nx.old.ext(q, n, s, i, l, e, o, od), r0)))))

def look.of(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, c0), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +v0: Fl.Atom, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +q: Sa.Vals4, +inv: Kn.Inv(ls, m, ks, e, g), +nw: Sa.New(q, Some{v0}, a, x, g), +od: Sa.Old(q, n, s, i, l, e), +h: K.Yes(Rc.Is.at(zs, b, k, j, f) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks) && Te.code.same(c0, f, zs, z, ks))), +kn: Wr.Known(q, e, b, k, j), r0: Sa.Out(Some{v0}, False{}, q, d, f, zs, z, ks, e, g, F, t)) -> Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), t):
  match kn:
    case Tuple{+y, Tuple{+u, +rd}}:
      match r0:
        case Inl{Tuple{+y1, Tuple{+w, Tuple{+u1, Tuple{+res, Tuple{Tuple{+o, r0}, te}}}}}}:
          +t1 = Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)
          +r = {r0 : {Sa.Lookv(q, y1) == Some{o} : E.Mv()}}
          Rn.old.do(p, Fl.State{Fl.Code.at{b, k, j, c, c0}, e, F}, t, fi => (%Wr.at.ready(q, Js.Raw(p), e, F, b, k, j, c, c0, y, rd) : Rn.Seg(p, _, t); wait(p, c, c0, ihc, v0, a, x, n, s, i, l, f, zs, z, d, ls, m, ks, e, g, F, t, q, inv, nw, od, Rc.Code.one(f), y, o, (%Wr.one(Sa.Index(q), y, y1, u, u1) : {Sa.Lookv(q, _) == Some{o} : E.Mv()}; r), K.and.l(t1, Te.code.same(c0, f, zs, z, ks), K.and.r(Rc.Is.at(zs, b, k, j, f), t1 && Te.code.same(c0, f, zs, z, ks), h)), Inl{(y1, (w, (u1, (res, ((o, r), te)))))})))
        case Inr{Inl{Tuple{+y1, Tuple{+g1, Tuple{+u1, Tuple{+go, Tuple{+jn, te}}}}}}}:
          +t9 = Kn.inv.ls(zs, z, ks, e, g1, jn)
          +t6 = Sa.Lookv(q, y)
          -t10 = Wr.Found(t6, c, c0, e, F)
          -t4 = Te.code.same(c0, f, zs, z, ks)
          +t2 = Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)
          %Equal.sym(Fl.Step, t, St.At(f, g1, F), te) : Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), _)
          Is.at(f, zs, b, k, j, D => (@h1: K.Yes(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(D), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)) -> @h2: K.Yes(Rc.Same.code(c0, Rc.Mode.same{}, Rc.Code.two(D), zs, z, ks)) -> Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), St.At(D, g1, F))), K.and.l(Rc.Is.at(zs, b, k, j, f), t2 && t4, h), +b1 => +k1 => +j1 => +c2 => +d2 => +t0 => h1 => h2 => (-t8 = Rc.Atom.is(zs, j, j1); (+t7 = Rc.Atom.is(zs, k, k1); (+t5 = K.and.r(Rc.Atom.is(zs, b, b1), t7 && t8, t0); (+t3 = Kn.both.hold(b, b1, e, g1, Kn.atom(zs, b, b1, e, g1, t9, K.and.l(Rc.Atom.is(zs, b, b1), t7 && t8, t0))); Rn.both.do(p, Fl.State{Fl.Code.at{b, k, j, c, c0}, e, F}, Fl.State{Fl.Code.at{b1, k1, j1, c2, d2}, g1, F}, {==}, t02 => E.term.hold(e, b, g1, b1, t3, t02), t02 => (%Wr.at.ready(q, Js.Raw(p), e, F, b, k, j, c, c0, y, rd) : Rn.Seg(p, _, Fl.State.step.of(Js.Mid(p), Fl.State{Fl.Code.at{b1, k1, j1, c2, d2}, g1, F})); %Wr.at.ready(q, Js.Mid(p), g1, F, b1, k1, j1, c2, d2, y, Wr.ready.new(q, e, b, k, j, y, g1, b1, k1, j1, t3, Kn.both.hold(k, k1, e, g1, Kn.atom(zs, k, k1, e, g1, t9, K.and.l(t7, t8, t5))), Kn.both.hold(j, j1, e, g1, Kn.atom(zs, j, j1, e, g1, t9, K.and.r(t7, t8, t5))), rd)) : Rn.Seg(p, t10, _); E.opt(Fl.Val, t6, Rn.Seg(p, t10, Wr.Found(t6, c2, d2, g1, F)), no => (%Equal.sym(E.Mv(), t6, None{}, no) : Rn.Seg(p, Wr.Found(_, c, c0, e, F), Wr.Found(_, c2, d2, g1, F)); ihd(Rc.Mode.same{}, d2, zs, z, ks, e, g1, F, St.At(d2, g1, F), h2, ({==}, jn))), +o2 => +r2 => (%Equal.sym(E.Mv(), t6, Some{o2}, r2) : Rn.Seg(p, t10, Wr.Found(_, c2, d2, g1, F)); wait(p, c, c0, ihc, v0, a, x, n, s, i, l, f, zs, z, d, ls, m, ks, e, g, F, St.At(c2, Fl.Val.snoc(g1, o2), F), q, inv, nw, od, c2, y, o2, r2, h1, Inr{Inl{(y, (Fl.Val.snoc(g1, o2), (u, ((%r2 : {Fl.Val.if(_, Sa.Write(q, y)) == None{} : E.Mv()}; (%Wr.one(Sa.Index(q), y, y1, u, u1) : Sa.Gone(False{}, Some{v0}, q, _); go)), (Kn.inv.one(o2, zs, z, ks, e, g1, jn), {==})))))}}))))))))))(K.and.l(t2, t4, K.and.r(Rc.Is.at(zs, b, k, j, f), t2 && t4, h)))(K.and.r(t2, t4, K.and.r(Rc.Is.at(zs, b, k, j, f), t2 && t4, h)))
        case Inr{Inr{Inl{nn}}}:
          Wr.no.num(Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), t), Sa.Index(q), y, u, nn)
        case Inr{Inr{Inr{Tuple{+iw, Tuple{+nt, Tuple{+y1, Tuple{+u1, Tuple{+o, r0}}}}}}}}:
          +t11 = Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)
          +r = {r0 : {Sa.Lookv(q, y1) == Some{o} : E.Mv()}}
          Rn.old.do(p, Fl.State{Fl.Code.at{b, k, j, c, c0}, e, F}, t, fi => (%Wr.at.ready(q, Js.Raw(p), e, F, b, k, j, c, c0, y, rd) : Rn.Seg(p, _, t); wait(p, c, c0, ihc, v0, a, x, n, s, i, l, f, zs, z, d, ls, m, ks, e, g, F, t, q, inv, nw, od, Rc.Code.one(f), y, o, (%Wr.one(Sa.Index(q), y, y1, u, u1) : {Sa.Lookv(q, _) == Some{o} : E.Mv()}; r), K.and.l(t11, Te.code.same(c0, f, zs, z, ks), K.and.r(Rc.Is.at(zs, b, k, j, f), t11 && Te.code.same(c0, f, zs, z, ks), h)), Inr{Inr{Inr{(iw, (nt, (y1, (u1, (o, r)))))}}})))

def look(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, c0), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +v0: Fl.Atom, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +h: K.Yes(Rc.Wrap.is(ls, a, n, i, b, k, j) && (Rc.Is.at(zs, b, k, j, f) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks) && Te.code.same(c0, f, zs, z, ks)))), w: Sa.Wrapped(Rc.Wrap{Some{v0}, False{}, a, x, n, s, i, l, f, zs, z}, d, ls, m, ks, e, g, F, t)) -> Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), t):
  match w:
    case Tuple{+q, Tuple{+inv, Tuple{+nw, Tuple{+od, r0}}}}:
      -t1 = Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)
      look.of(p, c, c0, ihc, ihd, b, k, j, v0, a, x, n, s, i, l, f, zs, z, d, ls, m, ks, e, g, F, t, q, inv, nw, od, K.and.r(Rc.Wrap.is(ls, a, n, i, b, k, j), Rc.Is.at(zs, b, k, j, f) && (t1 && Te.code.same(c0, f, zs, z, ks)), h), Wr.known(q, ls, Some{v0}, a, x, n, s, i, l, e, g, b, k, j, Kn.inv.ls(ls, m, ks, e, g, inv), nw, od, K.and.l(Rc.Wrap.is(ls, a, n, i, b, k, j), Rc.Is.at(zs, b, k, j, f) && (t1 && Te.code.same(c0, f, zs, z, ks)), h)), r0)

# The write
# ---------

def written(q: Sa.Vals4, +ls: Rc.Levels(), +v0: Fl.Atom, +a: Fl.Atom, +x: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +w0: Fl.Atom, +il: Kn.Levs(ls, e, 0n, g), nw: Sa.New(q, Some{v0}, a, x, g), +h: K.Yes(Rc.Atom.is(ls, w0, v0))) -> Sa.Is(e, w0, Sa.Written(q)):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match nw:
        case Tuple{_, Tuple{_, Tuple{_, hv}}}:
          Kn.both.back(w0, v0, e, g, V, Kn.atom(ls, w0, v0, e, g, il, h), hv)

def put(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, c0), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +w0: Fl.Atom, +v0: Fl.Atom, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +h: K.Yes(Rc.Wrap.is(ls, a, n, i, b, k, j) && (Rc.Atom.is(ls, w0, v0) && (Te.code.add(c, d, ls, m, ks) && Te.code.same3(c0, f, zs, z, ks)))), w: Sa.Wrapped(Rc.Wrap{Some{v0}, True{}, a, x, n, s, i, l, f, zs, z}, d, ls, m, ks, e, g, F, t)) -> Rn.Seg(p, St.At(Fl.Code.put{b, k, j, w0, c, c0}, e, F), t):
  match w:
    case Tuple{+q, Tuple{+inv, Tuple{+nw, Tuple{+od, r0}}}}:
      +t5 = Kn.inv.ls(ls, m, ks, e, g, inv)
      +t3 = Rc.Atom.is(ls, w0, v0)
      +t2 = Te.code.add(c, d, ls, m, ks)
      -t1 = Te.code.same3(c0, f, zs, z, ks)
      +h1 = {K.and.r(Rc.Wrap.is(ls, a, n, i, b, k, j), t3 && (t2 && t1), h) : K.Yes(t3 && (t2 && t1))}
      {\{Tuple: +y => (-t4 = Rn.Seg(p, Wr.Found(Sa.Write(q, y), c, c0, e, F), t); \{Tuple: +u => +rd => Rn.old.do(p, Fl.State{Fl.Code.put{b, k, j, w0, c, c0}, e, F}, t, fi => (%Wr.put.ready(q, Js.Raw(p), e, F, b, k, j, w0, c, c0, y, written(q, ls, v0, a, x, e, g, w0, t5, nw, K.and.l(t3, t2 && t1, h1)), rd) : Rn.Seg(p, _, t); {\{Inl: \{Tuple: y1 => \{Tuple: +w2 => \{Tuple: u1 => \{Tuple: res => \{Tuple: _ => te => Wr.rest.hit(p, c, c0, ihc, d, ls, m, ks, e, g, F, t, inv, Sa.Write(q, y), w2, (%Wr.one(Sa.Index(q), y, y1, u, u1) : {Sa.Write(q, _) == Some{w2} : E.Mv()}; res), te, K.and.l(t2, t1, K.and.r(t3, t2 && t1, h1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Inl: \{Tuple: y1 => \{Tuple: g1 => \{Tuple: u1 => \{Tuple: go => \{Tuple: jn => te => Wr.rest.miss(p, c, c0, ihd, f, zs, z, ks, e, g1, F, t, jn, Sa.Write(q, y), (%Wr.one(Sa.Index(q), y, y1, u, u1) : {Sa.Write(q, _) == None{} : E.Mv()}; go), te, K.and.r(t2, t1, K.and.r(t3, t2 && t1, h1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Inl: nn => Wr.no.num(t4, Sa.Index(q), y, u, nn); \{Inr: \{Tuple: _ => \{Tuple: nt => _ => K.ff(t4, (%nt : {_ == True{} : Bool}; (+sk = Te.skips.is_nil(k, e, b, j); %written(q, ls, v0, a, x, e, g, w0, t5, nw, K.and.l(t3, t2 && t1, h1)) : K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); By.bool(Fl.Atom.is_term(e, w0), a2 => @h2: K.Yes(a2 || False{}) -> K.Yes(a2), h2 => {==}, h2 => h2)((%Wr.size.no(q, e, b, k, j, y, rd) : K.Yes(Fl.Atom.is_term(e, w0) || Fl.Val.skips(_, Maybe.default(&2, Fl.Val, Fl.Atom.val(e, b), Fl.Val.nil{}), Fl.Atom.val(e, j))); K.and.r(Fl.Atom.is_term(e, b), Fl.Atom.is_term(e, w0) || sk, fi)))))); \{}}; \{}}; \{}}}; \{}}}; \{}}} : @r02: Sa.Out(Some{v0}, True{}, q, d, f, zs, z, ks, e, g, F, t) -> t4}(r0))); \{}}); \{}} : @+kn2: Wr.Known(q, e, b, k, j) -> Rn.Seg(p, St.At(Fl.Code.put{b, k, j, w0, c, c0}, e, F), t)}(Wr.known(q, ls, Some{v0}, a, x, n, s, i, l, e, g, b, k, j, t5, nw, od, K.and.l(Rc.Wrap.is(ls, a, n, i, b, k, j), t3 && (t2 && t1), h)))
