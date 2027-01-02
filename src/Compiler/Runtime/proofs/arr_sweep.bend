# arrays: Rt.tidy.sweep, which frees the arrays that no word has
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_steps.bend as Ss
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_seal.bend as Ase
import ./arr_take.bend as Ak
import ./arr_push.bend as Au
import ./arr_set.bend as Ast
import ./arr_fill.bend as Af
import ./arr_get.bend as Ag
import ./arr_gap.bend as Agp
import ./arr_marks.bend as Mk
import ./arr_live.bend as Li
import ./arr_room.bend as Ar
import ./arr_walk.bend as Wa
import ./arr_dir.bend as Ad
import ./arr_bare.bend as Ab
import ./arr_heap.bend as Ah
import ./arr_heal.bend as He
import ./arr_look.bend as Al
import ./arr_half.bend as Afh
import ./arr_made.bend as Ad2
import ./arr_copy.bend as Ac

# The directory from its first block on
# -------------------------------------

def Ups(ds: List<&2, A.Blk>, acc: List<&2, A.Blk>) -> List<&2, A.Blk>:
  match ds:
    case Nil{}:
      acc
    case Con{x, rest}:
      Ups(rest, Con{x, acc})

def ups.in(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, in: A.Dir.in(ds, ws), h: Wa.Up.in(acc, ws, A.Dir.end(ds))) -> Wa.Up.in(Ups(ds, acc), ws, 8n):
  match ds in:
    case Nil{} _:
      h
    case Con{+x, +rest} Tuple{a, more}:
      ups.in(rest, Con{x, acc}, ws, more, (a, h))

def ups.end(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.end(Ups(ds, acc), 8n) == Wa.Up.end(acc, A.Dir.end(ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      ups.end(rest, Con{x, acc})

def ups.len(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.len(Ups(ds, acc)) == Nat.add(Wa.Up.len(ds), Wa.Up.len(acc)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      +a = Wa.Up.len(acc)
      Equal.trans(Nat, Wa.Up.len(Ups(rest, Con{x, acc})), Nat.add(n, 1n+a), 1n+Nat.add(n, a), ups.len(rest, Con{x, acc}), L.eq([n, a], [], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}))

def ups.kept(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Wa.Up.kept(Ups(ds, acc), 8n, es, ws, e)) -> Sp.And(Wa.Keep(ds, es, ws, e), Wa.Up.kept(acc, A.Dir.end(ds), es, ws, e)):
  match ds:
    case Nil{}:
      (Unit{}, h)
    case Con{+x, +rest}:
      {\{Tuple: k => \{Tuple: a => more => ((a, k), more); \{}}; \{}} : @h2: Sp.And(Wa.Keep(rest, es, ws, e), Wa.Up.kept(Con{x, acc}, A.Dir.end(rest), es, ws, e)) -> Sp.And(Wa.Keep(Con{x, rest}, es, ws, e), Wa.Up.kept(acc, A.Dir.end(Con{x, rest}), es, ws, e))}(ups.kept(rest, Con{x, acc}, es, ws, e, h))

def ups.tops(xs: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +f: Nt.Wd, +m: Ag.Reads(ds, f), +sub: Wa.Sub(xs, ds), h: Wa.Up.tops(acc, A.Dir.end(xs))) -> Wa.Up.tops(Ups(xs, acc), 8n):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      +b = A.Dir.end(rest)
      ups.tops(rest, Con{x, acc}, ds, f, m, Wa.sub.down(ds, x, rest, sub), (Agp.dir.tops(ds, f, b, x, Wa.sub.has(ds, xs, b, x, sub, Inl{({==}, {==})}), m), h))

# What a sweep saves
# ------------------

def Is.one(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{1n}:
      True{}
    case _:
      False{}

def keep.has(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +x: A.Blk, h: Wa.Keep(ds, es, ws, e), has: A.Dir.has(ds, b, x)) -> Sp.Alt(Wa.Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))):
  match ds h has:
    case Nil{} _ n:
      Empty.absurd(Sp.Alt(Wa.Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))), n)
    case Con{+y, _} Tuple{a, _} Inl{Tuple{eb, ey}}:
      %ey : Sp.Alt(Wa.Dead(ws, e, b, _), A.Dir.has(es, b, Ab.Bare(_)))
      %eb : Sp.Alt(Wa.Dead(ws, e, _, y), A.Dir.has(es, _, Ab.Bare(y)))
      a
    case Con{_, +rest} Tuple{_, more} Inr{l}:
      keep.has(rest, es, ws, e, b, x, more, l)

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case Nt.Wd.arr{a, _, _, _}:
      a
    case Nt.Wd.num{n}:
      n
    case _:
      0n

def Wd.s(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, s, _, _}:
      s
    case _:
      0n

def Wd.k(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, _, k, _}:
      k
    case _:
      0n

def sh.at(t: A.Sh, +b: Nat) -> {Wd.at(A.Sh.wd(t, b)) == b : Nat}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def sh.same(+t: A.Sh, +u: A.Sh, +b: Nat, +c: Nat, -w: Nt.Wd, h: {w == A.Sh.wd(t, b) : Nt.Wd}, g: {w == A.Sh.wd(u, c) : Nt.Wd}) -> {b == c : Nat}:
  Equal.trans(Nat, b, Wd.at(A.Sh.wd(t, b)), c, Equal.sym(Nat, Wd.at(A.Sh.wd(t, b)), b, sh.at(t, b)),
    Equal.trans(Nat, Wd.at(A.Sh.wd(t, b)), Wd.at(A.Sh.wd(u, c)), c, Equal.cong(Nt.Wd, Nat, v => Wd.at(v), A.Sh.wd(t, b), A.Sh.wd(u, c), Equal.trans(Nt.Wd, A.Sh.wd(t, b), w, A.Sh.wd(u, c), Equal.sym(Nt.Wd, w, A.Sh.wd(t, b), h), g)), sh.at(u, c)))

def newest.named(+ds: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +c: Nat, +b: Nat, +t: A.Sh, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +ec: {c == A.Olds.top(us, 2n+b) : Nat}, +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us})) -> Mk.Named(ws, A.Dir.end(ds), c, t, b):
  %Equal.sym(Nat, c, A.Olds.top(us, 2n+b), ec) : Mk.Named(ws, A.Dir.end(ds), _, t, b)
  +a = A.Olds.top(us, 2n+b)
  +wd = {(+y2 = {A.Blk{t, m, eb, us} : A.Blk}; Ag.blk.word(y2, ds, ws, in, A.Olds.top(us, 2n+b), t, b, eb, Ag.reads.linked(ds, f, b, y2, rd, has), has, Al.dir.block(ds, ws, b, y2, in, has), {==}, Ag.at.top(us, eb, 2n+b))) : Ag.Word.at(ds, ws, a, A.Sh.wd(t, b))}
  +y = {A.Blk{t, m, eb, us} : A.Blk}
  (K.p2.fst(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), (Al.held.high(ds, a, 1n, K.p2.snd(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd)),
    K.le.trans(3n+b, Nat.add(A.Blk.size(y), b), A.Dir.end(ds), Ase.size.head(t, Nt.Flat.size(m), b), Al.has.low(ds, b, y, has))))

def tops.ok(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> Mk.Words.ok(ns, ws, A.Dir.end(ds)):
  match vs ns h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+v, +rest} Con{+w, +more} Tuple{a, b}:
      ({\{Inl: \{Tuple: no => e => Inl{(%Equal.sym(Nt.Wd, w, v, e) : Mk.No.arr(_); no)}; \{}}; \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: +k => \{Tuple: +c => \{Tuple: +j => \{Tuple: _ => \{Tuple: +u2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: ew => \{Tuple: _ => \{Tuple: +b2 => \{Tuple: +t => \{Tuple: +m => \{Tuple: +eb => \{Tuple: +us => \{Tuple: +ec => \{Tuple: +has => \{Tuple: +le => \{Tuple: +at => _ => Inr{(c, (j, (k, (t, (b2, (u2, (ew, (Afh.fits.of(f, ds, max, c, t, eb, j, k, flat, (b2, (A.Blk{t, m, eb, us}, (has, ({==}, (%Equal.sym(Nat, c, A.Olds.top(us, 2n+b2), ec) : {A.Vers.at(us, eb, 2n+b2, _) == Some{eb} : Maybe<&2, List<&2, A.Row()>>}; Ag.at.top(us, eb, 2n+b2)))))), le, at), newest.named(ds, f, ws, rd, in, c, b2, t, m, eb, us, ec, has)))))))))}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: He.Top(d0, ds, v, w) -> Mk.Word.ok(w, ws, A.Dir.end(ds))}(a), tops.ok(d0, ds, f, max, hm, flat, ws, rd, in, rest, more, b))
    case Nil{} Con{_, _} n:
      Empty.absurd(Mk.Words.ok(ns, ws, A.Dir.end(ds)), n)
    case Con{_, _} Nil{} n:
      Empty.absurd(Mk.Words.ok(ns, ws, A.Dir.end(ds)), n)

def tops.len(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> {M.len(vs) == M.len(ns) : Nat}:
  match vs ns h:
    case Nil{} Nil{} _:
      {==}
    case Con{_, +rest} Con{_, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, M.len(rest), M.len(more), tops.len(d0, ds, rest, more, b))
    case Nil{} Con{_, _} n:
      Empty.absurd({M.len(vs) == M.len(ns) : Nat}, n)
    case Con{_, _} Nil{} n:
      Empty.absurd({M.len(vs) == M.len(ns) : Nat}, n)

def arr.no(+a: Nat, +i: Nat, +k: Nat, +u: Bool, h: Mk.No.arr(Nt.Wd.arr{a, i, k, u})) -> Empty:
  K.ft(Empty, K.some.inj(Bool, True{}, False{}, h))

def saved.of(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +keep: Wa.Keep(ds, es, ws, A.Dir.end(ds)), +v: Nt.Wd, +w: Nt.Wd, +n: Nt.Wd, h: He.Top(d0, ds, v, w), g: Mk.Word.noted(w, n, ws, A.Dir.end(ds))) -> He.Same(d0, es, v, n):
  match h g:
    case Inl{Tuple{no, e}} Inl{Tuple{_, e2}}:
      Inl{(no, Equal.trans(Nt.Wd, n, w, v, e2, e))}
    case Inl{Tuple{no, e}} Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{_, Tuple{_, Tuple{+ua, Tuple{ew, _}}}}}}}}:
      Empty.absurd(He.Same(d0, es, v, n), arr.no(a, i, k, ua, (%ew : Mk.No.arr(_); %Equal.sym(Nt.Wd, w, v, e) : Mk.No.arr(_); no)))
    case Inr{Tuple{_, Tuple{_, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{_, Tuple{+u2, Tuple{_, Tuple{_, Tuple{ew, _}}}}}}}}}}} Inl{Tuple{no, _}}:
      Empty.absurd(He.Same(d0, es, v, n), arr.no(c, j, k, u2, (%ew : Mk.No.arr(_); no)))
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{+ev, Tuple{+ew, Tuple{+arr, new}}}}}}}}}}}} Inr{Tuple{+c2, Tuple{+i, Tuple{+k2, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{+ew2, Tuple{+en, Tuple{Tuple{+at, _}, one}}}}}}}}}}:
      +ee = {Equal.trans(Nt.Wd, Nt.Wd.arr{c, j, k, u2}, w, Nt.Wd.arr{c2, i, k2, ua}, Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k, u2}, ew), ew2) : {Nt.Wd.arr{c, j, k, u2} == Nt.Wd.arr{c2, i, k2, ua} : Nt.Wd}}
      +e1 = {Equal.cong(Nt.Wd, Nat, x => Wd.at(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {c == c2 : Nat}}
      +e2 = {Equal.cong(Nt.Wd, Nat, x => Wd.s(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {j == i : Nat}}
      +e3 = {Equal.cong(Nt.Wd, Nat, x => Wd.k(x), Nt.Wd.arr{c, j, k, u2}, Nt.Wd.arr{c2, i, k2, ua}, ee) : {k == k2 : Nat}}
      Inr{(a, (s, (k, (2n+b, (j, (u, (ua, (z, (ev, ((%Equal.sym(Nat, j, i, e2) : {n == Nt.Wd.arr{2n+b, _, k, ua} : Nt.Wd}; %Equal.sym(Nat, k, k2, e3) : {n == Nt.Wd.arr{2n+b, i, _, ua} : Nt.Wd}; en), (arr,
        {\{Tuple: +b3 => \{Tuple: +t2 => \{Tuple: +m => \{Tuple: +eb => \{Tuple: +us => \{Tuple: +ec => \{Tuple: +has => more => (+nm = {newest.named(ds, f, ws, rd, in, c, b3, t2, m, eb, us, ec, has) : Mk.Named(ws, A.Dir.end(ds), c, t2, b3)}; +bb = {sh.same(t2, t, b3, b, A.At(ws, c), K.p2.fst(A.Is(ws, c, A.Sh.wd(t2, b3)), Sp.And(Sp.Le(1n+c, A.Dir.end(ds)), Sp.Le(3n+b3, A.Dir.end(ds))), nm), (%Equal.sym(Nat, c, c2, e1) : A.Is(ws, _, A.Sh.wd(t, b)); at)) : {b3 == b : Nat}}; +one2 = {(%Equal.sym(Nat, b3, b, bb) : A.Is(ws, Nat.add(Mk.Group(_), A.Dir.end(ds)), Nt.Wd.num{1n}); one) : A.Is(ws, Nat.add(Mk.Group(b3), A.Dir.end(ds)), Nt.Wd.num{1n})}; +y = {A.Blk{t2, m, eb, us} : A.Blk}; %bb : A.Arr(es, 2n+_, j, k, z); He.newest.arr(es, 2n+b3, j, k, z, (b3, (t2, (m, (eb, (Nil{}, ({==}, ({\{Inr: k22 => k22; \{Inl: \{Tuple: z2 => _ => Empty.absurd(A.Dir.has(es, b3, Ab.Bare(y)), (+e22 = {Equal.trans(Nt.Wd, Nt.Wd.num{0n}, A.At(ws, Nat.add(Mk.Group(b3), A.Dir.end(ds))), Nt.Wd.num{1n}, Equal.sym(Nt.Wd, A.At(ws, Nat.add(Mk.Group(b3), A.Dir.end(ds))), Nt.Wd.num{0n}, z2), one2) : {Nt.Wd.num{0n} == Nt.Wd.num{1n} : Nt.Wd}}; K.ff(Empty, Equal.cong(Nt.Wd, Bool, v2 => Is.one(v2), Nt.Wd.num{0n}, Nt.Wd.num{1n}, e22)))); \{}}; \{}}} : @h2: Sp.Alt(Wa.Dead(ws, A.Dir.end(ds), b3, y), A.Dir.has(es, b3, Ab.Bare(y))) -> A.Dir.has(es, b3, Ab.Bare(y))}(keep.has(ds, es, ws, A.Dir.end(ds), b3, y, keep, has)), more))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: He.Newest(ds, c, j, k, z) -> A.Arr(es, 2n+b, j, k, z)}(new))))))))))))}

def saved.all(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +ws: List<&2, Nt.Wd>, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, ws), +keep: Wa.Keep(ds, es, ws, A.Dir.end(ds)), vs: List<&2, Nt.Wd>, us: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, us), g: Mk.Words.noted(us, ns, ws, A.Dir.end(ds))) -> He.Sames(d0, es, vs, ns):
  match vs us ns h g:
    case Nil{} Nil{} Nil{} _ _:
      Unit{}
    case Con{+v, +vs1} Con{+u, +us1} Con{+n, +ns1} Tuple{a, b} Tuple{c, d}:
      (saved.of(d0, ds, es, f, ws, rd, in, keep, v, u, n, a, c), saved.all(d0, ds, es, f, ws, rd, in, keep, vs1, us1, ns1, b, d))
    case Nil{} Con{_, _} +ns1 n _:
      Empty.absurd(He.Sames(d0, es, vs, ns1), n)
    case Con{_, _} Nil{} +ns1 n _:
      Empty.absurd(He.Sames(d0, es, vs, ns1), n)
    case Nil{} Nil{} Con{_, _} _ n:
      Empty.absurd(He.Sames(d0, es, vs, ns), n)
    case Con{_, _} Con{_, _} Nil{} _ n:
      Empty.absurd(He.Sames(d0, es, vs, ns), n)

# The code
# --------

def Sweep.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs))))))

def Sweep.run(+q: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, [], s, fs)

# how many marks the directory of e words needs
def Need(+e: Nat) -> Nat:
  1n+Mk.Group(e)

def need.exp(+e: Nat, +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Need(e)}} : Maybe<&2, Nt.Wd>}:
  +x = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
  Ao.op.at(Nt.Op.add{}, Mk.Group.exp(x), Some{Nt.Wd.num{1n}}, Nt.Wd.num{Mk.Group(e)}, Nt.Wd.num{1n}, Some{Nt.Wd.num{Need(e)}}, Wa.group.at(x, e, fe, Ao.plus(0n, e, e, K.add.zero(e), fe)), {==}, Ao.add(Mk.Group(e), 1n, Need(e), {==}, fn))

def top.moves(s: Nt.State, t: Nt.State, +tp: Nat, mv: As.Moves(s, t), h: Wa.Top.is(s, tp)) -> Wa.Top.is(t, tp):
  match s t mv:
    case Nt.State{_, +gs, _, _, _} Nt.State{_, +hs, _, _, _} Tuple{_, Tuple{e, _}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, e) : {Nt.Wds.get(_, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}
      h

# the state when Rt.tidy.heal starts
def First(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat) -> Nt.State:
  Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)})

# there is no memory to give each version a block
def code.full(s: Nt.State, t: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      +s0 = {s : Nt.State}
      +t0 = {t : Nt.State}
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, t0}, code, {==},
        (Nt.Wd.num{Ft.Words(z)}, (First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)),
          ([old, Nt.Wd.adr{tp}], (Nt.Wd.none{}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt, {==})), (hl, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))))

# the memory of arrays, with the words 2, 3 and 5 empty
def Ws3(+f: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Nt.Flat.sets(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n})

def Ws5(+f: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Ws3(f), 5n, Nt.Wd.num{0n})

# the state t after the marks have a place, when f is its memory
def Placed(+t: Nt.State, +f: Nt.Wd) -> Nt.State:
  Ao.With(Agp.Named.s(t, f, 0n, 0n), Nt.Wd.flat{Ws5(f), Nt.Flat.pages(f)})

def fuel(+n: Nat, +q: Nat, +le: Sp.Le(1n+n, q)) -> {Nat.add(n, 1n+Nat.sub(q, 1n+n)) == q : Nat}:
  +j = Nat.sub(q, 1n+n)
  Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), q, L.eq([n, j], [], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}), K.le.sub(1n+n, q, le))

def heal.at(+vs: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +o: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: He.Heal.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +steps: Sp.Le(Ac.Steps(max), j),
  +fines: He.Fines(ds, vs), +h: He.Heaps(vs, o, y, pages, max, ds, s)) -> He.Healed(ds, ds, vs, o, max, s, He.Heal.run(q, 2n+o, y, s, fs)):
  %ej : He.Healed(ds, ds, vs, o, max, s, He.Heal.run(_, 2n+o, y, s, fs))
  He.heal.run(vs, ds, ds, j, o, y, pages, max, s, fs, found, hm, cy, hy, steps, Ad.stay.after(ds, ds, Ad.stay.refl(ds)), fines, h)

# twice as many words as blocks
def len.end(ds: List<&2, A.Blk>) -> Sp.Le(Nat.add(Wa.Up.len(ds), Wa.Up.len(ds)), A.Dir.end(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      L.le([n, A.Dir.end(rest), A.Blk.size(x)], [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.V{2n}, L.V{1n}}, (len.end(rest), (Agp.size.two(x), {==})))

def group.le(+e: Nat) -> Sp.Le(Mk.Group(e), e):
  +a1 = Nt.Nat.half(e)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +a6 = Nt.Nat.half(a5)
  K.le.trans(a6, a5, e, Mk.half.le(a5), K.le.trans(a5, a4, e, Mk.half.le(a4), K.le.trans(a4, a3, e, Mk.half.le(a3), K.le.trans(a3, a2, e, Mk.half.le(a2), K.le.trans(a2, a1, e, Mk.half.le(a1), Mk.half.le(e))))))

# a directory has more words than marks
def need.le(e: Nat, le: Sp.Le(8n, e)) -> Sp.Le(Need(e), e):
  match e:
    case 0n:
      K.ff(Sp.Le(Need(0n), 0n), le)
    case 1n:
      K.ff(Sp.Le(Need(1n), 1n), le)
    case 2n+(+p):
      +a1 = Nt.Nat.half(2n+p)
      K.le.trans(1n+Mk.Group(2n+p), 1n+a1, 2n+p, (+a12 = Nt.Nat.half(a1); +a2 = Nt.Nat.half(a12); +a3 = Nt.Nat.half(a2); +a4 = Nt.Nat.half(a3); +a5 = Nt.Nat.half(a4); K.le.trans(a5, a4, a1, Mk.half.le(a4), K.le.trans(a4, a3, a1, Mk.half.le(a3), K.le.trans(a3, a2, a1, Mk.half.le(a2), K.le.trans(a2, a12, a1, Mk.half.le(a12), Mk.half.le(a1)))))), Mk.half.le(p))

def four.is(+ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, h: A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max)) -> A.Flat.is(Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg}, ds, max):
  (in, ((w0, (gap, (_, (lg, n6)))), (w1, more))) = h
  +w = {Nt.Wd.num{Ft.Words(z)} : Nt.Wd}
  +ps = {[Am.Put{4n, w}] : List<&2, Am.Put>}
  (Am.dir.out(ds, ps, ws, (Inl{{==}}, Unit{}), in), ((Af.w.zero(ds, ws, ps, (Inr{{==}}, Unit{}), w0), (Af.gap.stay(ds, ds, ws, ps, (Inr{{==}}, Unit{}), +b => +n => g => g, gap), ((Ft.Words(z), (Am.sets.same(ws, 4n, w), fz)),
    (Af.log.stay(ds, ws, ps, (Inl{{==}}, Unit{}), lg), Af.num.stay(ws, ps, 5n, 7n, 6n, {==}, {==}, (Inl{{==}}, Unit{}), n6))))), (Af.w.one(pg, Nat.mul(pg, Nt.Page.words()), ws, ps, (Inr{{==}}, Unit{}), w1), more)))

def ask.of(+n: Nat, +top: Nat, +a: U32, +le: Sp.Le(n, top), h: Sp.Le(top, U32.to_nat(a))) -> Sp.Le(n, U32.to_nat(a)):
  K.le.trans(n, top, U32.to_nat(a), le, h)

def need.ask(+n: Nat, +top: Nat, +c: Ft.Cap(Sp.Pages.most(), top), +le: Sp.Le(n, top)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  ask.of(n, top, Sp.Ask.most(), le, Ft.cap.ask(top, c))

def tops.sames(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, h: He.Tops(d0, ds, vs, ns)) -> He.Sames(d0, ds, vs, ns):
  match vs ns h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+v, +rest} Con{+w, +more} Tuple{a, b}:
      (He.top.same(d0, ds, v, w, a), tops.sames(d0, ds, rest, more, b))
    case Nil{} Con{_, _} n:
      Empty.absurd(He.Sames(d0, ds, vs, ns), n)
    case Con{_, _} Nil{} n:
      Empty.absurd(He.Sames(d0, ds, vs, ns), n)

# the first word still says where the blocks end
def ends.some(+s: Nt.State, +t: Nt.State, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +i0: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 0n, Nt.Wd.num{A.Dir.end(ds)}), g: He.Grew(s, t, es), h: A.Ends.at(es, Nt.Flat.ws(Nt.State.flat(t)))) -> A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}):
  match g h:
    case _ Inr{i}:
      i
    case Inr{Tuple{+b, Tuple{+x, Tuple{_, has}}}} Inl{Tuple{_, e}}:
      Empty.absurd(A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}), (%e : A.Dir.has(_, b, x); has))
    case Inl{+e} Inl{Tuple{z, _}}:
      +i1 = {(%Equal.sym(Nt.Wd, Nt.State.flat(t), Nt.State.flat(s), e) : A.Is(Nt.Flat.ws(_), 0n, Nt.Wd.num{A.Dir.end(ds)}); i0) : A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(ds)})}
      +w = A.At(Nt.Flat.ws(Nt.State.flat(t)), 0n)
      +n = {Equal.cong(Nt.Wd, Nat, v => Wd.at(v), Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.num{0n}, Equal.trans(Nt.Wd, Nt.Wd.num{A.Dir.end(ds)}, w, Nt.Wd.num{0n}, Equal.sym(Nt.Wd, w, Nt.Wd.num{A.Dir.end(ds)}, i1), z)) : {A.Dir.end(ds) == 0n : Nat}}
      K.ff(A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(es)}), (%n : Sp.Le(8n, _); Am.end.low(ds)))

def ends.of(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Ends.at(ds, Nt.Flat.ws(f)):
  (_, ((w0, _), _)) = h
  w0

# The sweep
# ---------

# the state s, whose arrays are ds, is ready for the sweep of the words vs from 2+o to tp
def Sure(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat) -> Data:
  Sp.And(Sp.And({Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, Sp.And(A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), Sp.And(He.Heaps(vs, o, tp, pages, max, ds, s), He.Fines(ds, vs)))),
    Sp.And(Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(pages, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), Sp.And(Wa.Top.is(s, tp), {2n+o == Rt.Layout.old(y) : Nat})))),
      Sp.And({Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, Sp.Le(Nat.add(M.len(vs), 1n+Ac.Steps(max)), q))))

# after a sweep the words vs of ds are ns, which stand for the same in es
def Tidied(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +o: Nat, +max: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Ah.Shift(o, s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+o) == ns : List<&2, Nt.Wd>}, He.Sames(ds, es, vs, ns))))))))

# After Rt.array.high there is a place for the marks at e. The words of arrays are ws there, and
# the walk starts in the state w, with the marks
def Marked(+q: Nat, +o: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, v => Hp.Ex(Nt.State, w => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, Sp.And({Mk.Scan.run(q, 2n+o, tp, e, v, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res},
    Sp.And(As.Moves(t2, v), Sp.And(Ah.Shift(o, t2, w), Sp.And({Nt.State.flat(w) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}, Sp.And(Am.Out(ps, 0n, e), Sp.And(Mk.Bits(Need(e), Am.Puts(ps, ws), e), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(w), 2n+o) == ns : List<&2, Nt.Wd>}, Mk.Words.noted(vs, ns, Am.Puts(ps, ws), e)))))))))))))

def out.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>, +lo: Nat, +hi: Nat, h: Am.Out(xs, lo, hi), g: Am.Out(ys, lo, hi)) -> Am.Out(Au.Then(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Am.Put{_, _}, +rest} Tuple{a, more}:
      (a, out.app(rest, ys, lo, hi, more, g))

# numbers of a sweep of ds in the memory f
def Sizes(+ds: List<&2, A.Blk>, +f: Nt.Wd, +q: Nat) -> Data:
  Sp.And(Sp.Le(Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), A.Flat.end(f)), Sp.And(Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), Sp.Le(4n+Nat.add(A.Dir.end(ds), A.Dir.end(ds)), q)))

def cap.mul(+k: U32, +f: Nt.Wd, c: Ft.Cap(k, A.Flat.end(f))) -> Ft.Cap(k, Nat.mul(Nt.Flat.pages(f), Nt.Page.words())):
  c

def Marks.ready(+q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +us: List<&2, Nt.Wd>, +u: Nt.State) -> Data:
  Sp.And({Hp.Mem.words(M.len(us), Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}, Sp.And({Nat.add(M.len(us), 2n+o) == tp : Nat}, Sp.And({Ah.State.pages(u) == pages : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), Sp.And(Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), Sp.Le(1n+M.len(us), q))))))

def top.shift(-o: Nat, s: Nt.State, t: Nt.State, +tp: Nat, sh: Ah.Shift(o, s, t), h: Wa.Top.is(s, tp)) -> Wa.Top.is(t, tp):
  match s t sh:
    case Nt.State{_, +gs, _, _, _} Nt.State{_, +hs, _, _, _} Tuple{_, Tuple{e, _}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, e) : {Nt.Wds.get(_, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}
      h

def firsts.is(+vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> He.Heaps(vs, o, tp, pages, max, ds, First(s, ws, pg, z)):
  (same, (ey, (ep, (em, is0)))) = h
  +n = M.len(vs)
  +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
  +s1 = First(s, ws, pg, z)
  +sh = {Ah.shift.of(o, s, s1, As.moves.with(s, f1)) : Ah.Shift(o, s, s1)}
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(s1), 2n+o), Hp.Mem.words(n, Sp.State.mem(s), 2n+o), vs, Ah.with.words(n, s, f1, o), same), (ey, (Equal.trans(Nat, Ah.State.pages(s1), Ah.State.pages(s), pages, Ah.shift.pages(o, s, s1, sh), ep), (Equal.trans(Nat, Sp.State.max(s1), Sp.State.max(s), max, Ah.shift.max(o, s, s1, sh), em),
    (%Equal.sym(Nt.Wd, Nt.State.flat(s1), f1, Ao.flat.with(s, f1)) : A.Flat.is(_, ds, max); four.is(ws, pg, z, ds, max, fz, (%hf : A.Flat.is(_, ds, max); is0)))))))

def ready.moves(+q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +us: List<&2, Nt.Wd>, +t: Nt.State, +u: Nt.State, +mv: As.Moves(t, u), h: Marks.ready(q, o, tp, pages, us, t)) -> Marks.ready(q, o, tp, pages, us, u):
  (same, (ey, (ep, more))) = h
  +n = M.len(us)
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(u), 2n+o), Hp.Mem.words(n, Sp.State.mem(t), 2n+o), us, Ah.moves.words(n, t, u, o, mv), same), (ey, (Equal.trans(Nat, Ah.State.pages(u), Ah.State.pages(t), pages, Ah.shift.pages(o, t, u, Ah.shift.of(o, t, u, mv)), ep), more)))

# the runs of the state t, in which each array of the words us is a newest version
def sweep.high(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp),
  +hl: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, +i1: A.Is(Nt.Flat.ws(Nt.State.flat(t)), 0n, Nt.Wd.num{A.Dir.end(ds)}), +flat: A.Flat.is(Nt.State.flat(t), ds, max), +tops: He.Tops(d0, ds, vs, us), +ready: Marks.ready(q, o, tp, pages, us, t), +sh: Ah.Shift(o, s, t),
  +et: Sp.Le(A.Dir.end(ds), A.Flat.end(Nt.State.flat(t))), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +nt: Sp.Le(Need(A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))), h: Ar.High.got(ds, max, Need(A.Dir.end(ds)), t, Ar.High.run(q, Need(A.Dir.end(ds)), t, fs))) -> Tidied(d0, vs, o, max, s, Sweep.run(1n+q, s, fs)):
  match h:
    case Tuple{_, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{is0, Inl{no}}}}}}:
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      (u, (ds, (us, ({\{Nt.State: +m => +gs => +pages3 => +max3 => +oks => \{Nt.State: +m1 => +gs1 => +pages1 => +max1 => +oks1 => \{Nt.State: +m2 => +gs2 => +pages2 => +max2 => +oks2 => \{Tuple: code => _ => +hf2 => +tt2 => +hl2 => +ht2 => +hi2 => (+s0 = {Nt.State{m, gs, pages3, max3, oks} : Nt.State}; +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}; +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}; +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}; +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}}); D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, u0}, code, {==}, (Nt.Wd.num{Ft.Words(z)}, (First(s0, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf2, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)), ([old, Nt.Wd.adr{tp}], (Nt.Wd.num{0n}, (t0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt2, {==})), (hl2, Inr{({==}, (Nt.Wd.num{e}, (Ao.fetch(t0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht2, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1), ([Nt.Wd.num{Need(e)}], (Nt.Wd.none{}, (u0, (Ao.cons(ne, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, need.exp(e, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Need(e), A.Flat.end(f), c, nt)), {==}), (hi2, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))}))))))))))); \{}}; \{}}; \{}}; \{}} : @s2: Nt.State -> @t2: Nt.State -> @u2: Nt.State -> @found2: Sweep.found(y, z, fs) -> @+hf2: {Nt.State.flat(s2) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> @+tt2: Wa.Top.is(s2, tp) -> @+hl2: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s2, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t2} : Nt.Res} -> @+ht2: {Nt.State.flat(t2) == f : Nt.Wd} -> @+hi2: {Ar.High.run(q, Need(e), t2, fs) == Nt.Res.ret{Nt.Wd.none{}, u2} : Nt.Res} -> {Sweep.run(1n+q, s2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res}}(s, t, u, found, hf, tt, hl, {==}, (%no : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er)),
        (Ah.shift.trans(o, s, t, u, sh, Ah.shift.of(o, t, u, mv)), (is0, ((%Equal.sym(Nat, M.len(vs), M.len(us), tops.len(d0, ds, vs, us, tops)) : {Hp.Mem.words(_, Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}; {\{Tuple: same2 => _ => same2; \{}} : @h6: Marks.ready(q, o, tp, pages, us, u) -> {Hp.Mem.words(M.len(us), Sp.State.mem(u), 2n+o) == us : List<&2, Nt.Wd>}}(ready.moves(q, o, tp, pages, us, t, u, mv, ready))), tops.sames(d0, ds, vs, us, tops))))))))
    case Tuple{_, Tuple{+u, Tuple{er, Tuple{+mv, Tuple{+is0, Inr{Tuple{yes, room0}}}}}}}:
      +room = {room0 : Sp.Le(Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(u)))}
      +e = A.Dir.end(ds)
      +f = Nt.State.flat(t)
      +f2 = Nt.State.flat(u)
      +c2 = {As.flat.cap(f2, ds, max, hm, is0) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f2))}
      +et2 = {Ar.flat.end(f2, ds, max, is0) : Sp.Le(e, A.Flat.end(f2))}
      +hq = {L.le([e, A.Flat.end(f2), Ad2.Most(max), q], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{2n}, L.C{8n}}}, L.V{3n}}], L.P{L.C{4n}, L.P{L.V{0n}, L.V{0n}}}, L.V{3n}, (et2, (Ad2.end.most(f2, ds, max, is0), (et2, (Ad2.end.most(f2, ds, max, is0), (steps, {==})))))) : Sp.Le(4n+Nat.add(e, e), q)}
      +hi = {(%yes : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{_, u} : Nt.Res}; er) : {Ar.High.run(q, Need(e), t, fs) == Nt.Res.ret{Nt.Wd.num{e}, u} : Nt.Res}}
      +su = {Ah.shift.trans(o, s, t, u, sh, Ah.shift.of(o, t, u, mv)) : Ah.Shift(o, s, u)}
      {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: fc => \{Tuple: fsc => fw => \{Tuple: +room4 => \{Tuple: +c4 => +hq0 => (+f3 = Nt.State.flat(u); +e4 = A.Dir.end(ds); +t23 = Placed(u, f3); +pg4 = Nt.Flat.pages(f3); +is3 = {Agp.named.is(f3, ds, max, 0n, 0n, Inl{(Agp.named.two(Nt.Flat.ws(f3), 0n, 0n), Am.sets.same(Nt.Flat.sets(Nt.Flat.ws(f3), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n}))}, is0) : A.Flat.is(Nt.Wd.flat{Ws3(f3), pg4}, ds, max)}; +in = {Am.dir.out(ds, [Am.Put{5n, Nt.Wd.num{0n}}], Ws3(f3), (Inl{{==}}, Unit{}), {\{Tuple: in2 => _ => in2; \{}} : @h24: A.Flat.is(Nt.Wd.flat{Ws3(f3), pg4}, ds, max) -> A.Dir.in(ds, Nt.Flat.ws(Nt.Wd.flat{Ws3(f3), pg4}))}(is3)) : A.Dir.in(ds, Ws5(f3))}; +rd = {Ag.flat.reads(ds, f3, max, c4, is0) : Ag.Reads(ds, f3)}; +mt = Ak.step.moves(u, Agp.Named.s(u, f3, 0n, 0n), Nt.Wd.flat{Ws5(f3), Nt.Flat.pages(f3)}, Agp.named.moves(u, f3, 0n, 0n)); +ge = {L.le([Mk.Group(e4), e4], [L.F{L.V{0n}, L.V{1n}}], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, (group.le(e4), {==})) : Sp.Le(1n+Need(e4), 4n+Nat.add(e4, e4))}; +nq = {K.le.trans(1n+Need(e4), 4n+Nat.add(e4, e4), q, ge, hq0) : Sp.Le(1n+Need(e4), q)}; +mk = {\{Tuple: room2 => \{Tuple: c22 => _ => \{Tuple: same => \{Tuple: ey => \{Tuple: ep => \{Tuple: pp => \{Tuple: +hy => hq3 => \{Tuple: +ps2 => \{Tuple: +v3 => \{Tuple: \{Tuple: er4 => \{Tuple: +mv3 => fl => \{Tuple: +out => bits => (+e2 = A.Dir.end(ds); +ws2 = Am.Puts(ps2, Ws5(f3)); {\{Tuple: +qs => \{Tuple: +v22 => \{Tuple: +ns => \{Tuple: er2 => \{Tuple: +sh2 => \{Tuple: fl2 => \{Tuple: +ones => \{Tuple: wd => noted => (+w12 = Am.Puts(ps2, Ws5(f3)); +rs = Au.Then(ps2, qs); +eq = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(rs, Ws5(f3)), Am.Puts(qs, w12), Au.then.puts(ps2, qs, Ws5(f3))) : {Am.Puts(qs, w12) == Am.Puts(rs, Ws5(f3)) : List<&2, Nt.Wd>}}; (rs, (v3, (v22, (ns, (er4, (er2, (mv3, (Ah.shift.trans(o, t23, v3, v22, Ah.shift.of(o, t23, v3, mv3), sh2), ((%eq : {Nt.State.flat(v22) == Nt.Wd.flat{_, Nt.Flat.pages(f3)} : Nt.Wd}; fl2), (out.app(ps2, qs, 0n, e2, out, Mk.ones.out(qs, e2, Nat.add(Need(e2), e2), ones)), ((%eq : Mk.Bits(Need(e2), _, e2); Mk.ones.bits(qs, Need(e2), w12, e2, e2, Nat.add(Need(e2), e2), ones, bits)), (wd, (%eq : Mk.Words.noted(us, ns, _, e2); noted)))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h22: Mk.Scanned(us, o, e2, Need(e2), Am.Puts(ps2, Ws5(f3)), Nt.Flat.pages(f3), v3, Mk.Scan.run(q, 2n+o, tp, e2, v3, fs)) -> Marked(q, o, e2, tp, us, t23, Ws5(f3), Nt.Flat.pages(f3), fs)}((%fuel(M.len(us), q, hq3) : Mk.Scanned(us, o, e2, Need(e2), ws2, Nt.Flat.pages(f3), v3, Mk.Scan.run(_, 2n+o, tp, e2, v3, fs)); Mk.scan.run(us, Nat.sub(q, 1n+M.len(us)), o, tp, e2, Need(e2), Nt.Flat.pages(f3), pages, fs, fsc, cap.mul(Sp.Pages.most(), f3, c22), pp, hy, K.le.refl(Need(e2)), room2, v3, ws2, fl, (+n = M.len(us); (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(v3), 2n+o), Hp.Mem.words(n, Sp.State.mem(u), 2n+o), us, Ah.moves.words(n, u, v3, o, As.moves.trans(u, t23, v3, mt, mv3)), same), (tops.ok(d0, ds, f3, max, hm, is0, ws2, rd, Am.dir.out(ds, ps2, Ws5(f3), Am.out.less(ps2, 0n, e2, 8n, e2, {==}, K.le.refl(e2), out), in), vs, us, tops), (ey, Equal.trans(Nat, Ah.State.pages(v3), Ah.State.pages(u), pages, Ah.shift.pages(o, u, v3, Ah.shift.of(o, u, v3, As.moves.trans(u, t23, v3, mt, mv3))), ep))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+sizes2: Sizes(ds, f3, q) -> @+ready2: Marks.ready(q, o, tp, pages, us, u) -> @h4: Mk.Cleared(Need(A.Dir.end(ds)), A.Dir.end(ds), Ws5(f3), Nt.Flat.pages(f3), t23, Mk.Clear.run(q, A.Dir.end(ds), Nat.add(Need(A.Dir.end(ds)), A.Dir.end(ds)), t23, fs)) -> Marked(q, o, A.Dir.end(ds), tp, us, t23, Ws5(f3), Nt.Flat.pages(f3), fs)}((room4, (c4, hq0)), ready.moves(q, o, tp, pages, us, t, u, mv, ready), (%fuel(Need(e4), q, nq) : Mk.Cleared(Need(e4), e4, Ws5(f3), pg4, t23, Mk.Clear.run(_, e4, Nat.add(Need(e4), e4), t23, fs)); Mk.clear.run(Need(e4), Nat.sub(q, 1n+Need(e4)), e4, Nat.add(Need(e4), e4), t23, Ws5(f3), pg4, fs, fc, Ao.flat.with(Agp.Named.s(u, f3, 0n, 0n), Nt.Wd.flat{Ws5(f3), pg4}), cap.mul(Sp.Pages.most(), f3, c4), {==}, room4))); {\{Tuple: +ps3 => \{Tuple: +v4 => \{Tuple: +w22 => \{Tuple: +ns2 => \{Tuple: +cl3 => \{Tuple: +sc3 => \{Tuple: +mv2 => \{Tuple: +sw => \{Tuple: fl3 => \{Tuple: +out2 => \{Tuple: bits2 => \{Tuple: wd2 => noted2 => (+t22 = Placed(u, Nt.State.flat(u)); +uw = {Ah.shift.trans(o, u, t22, w22, Ah.shift.of(o, u, t22, mt), sw) : Ah.Shift(o, u, w22)}; {\{Tuple: +room3 => \{Tuple: +c32 => hq02 => (+hq2 = {hq02 : Sp.Le(4n+Nat.add(A.Dir.end(ds), A.Dir.end(ds)), q)}; +e3 = A.Dir.end(ds); +xs = Ups(ds, Nil{}); +n3 = Wa.Up.len(xs); +m6 = Wa.Up.len(ds); +em = {Equal.trans(Nat, n3, Nat.add(m6, 0n), m6, ups.len(ds, Nil{}), K.add.zero(m6)) : {n3 == m6 : Nat}}; +hm2 = {len.end(ds) : Sp.Le(Nat.add(m6, m6), e3)}; +nq2 = {(%Equal.sym(Nat, n3, m6, em) : Sp.Le(1n+_, q); L.le([m6, e3, q], [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (hm2, (hq2, {==})))) : Sp.Le(1n+n3, q)}; +ej = fuel(n3, q, nq2); +ws5 = Am.Puts(ps3, Ws5(Nt.State.flat(u))); +pg3 = Nt.Flat.pages(Nt.State.flat(u)); {\{Tuple: +t4 => \{Tuple: +es => \{Tuple: er3 => \{Tuple: +m23 => \{Tuple: is02 => \{Tuple: _ => kept => (+n2 = M.len(us); +e22 = A.Dir.end(ds); (t4, (es, (ns2, ({\{Nt.State: +m5 => +gs5 => +pages5 => +max5 => +oks5 => \{Nt.State: +m12 => +gs12 => +pages12 => +max12 => +oks12 => \{Nt.State: +m22 => +gs22 => +pages22 => +max22 => +oks22 => \{Nt.State: +m3 => +gs3 => +pages32 => +max32 => +oks3 => \{Nt.State: +m4 => +gs4 => +pages4 => +max4 => +oks4 => \{Tuple: code2 => _ => +hf3 => +tt3 => +hl3 => +ht3 => +hi3 => +hu2 => +cl2 => +tv2 => +sc2 => h2 => (+s02 = {Nt.State{m5, gs5, pages5, max5, oks5} : Nt.State}; +t02 = {Nt.State{m12, gs12, pages12, max12, oks12} : Nt.State}; +u02 = {Nt.State{m22, gs22, pages22, max22, oks22} : Nt.State}; +v0 = {Nt.State{m3, gs3, pages32, max32, oks3} : Nt.State}; +w0 = {Nt.State{m4, gs4, pages4, max4, oks4} : Nt.State}; +we = {Nt.Wd.adr{e} : Nt.Wd}; +zero = {Nt.Wd.num{0n} : Nt.Wd}; +g2 = Ao.Wrote(f2, 2n, zero); +g3 = {Nt.Wd.flat{Ws3(f2), Nt.Flat.pages(f2)} : Nt.Wd}; +u1 = Ao.With(u02, g2); +u3 = Agp.Named.s(u02, f2, 0n, 0n); +ae = {Ao.plus(0n, e, e, K.add.zero(e), Ft.below(e, A.Flat.end(f), c, et)) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e}) == Some{we} : Maybe<&2, Nt.Wd>}}; +xe = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e}); +ne2 = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(xe), Some{Nt.Wd.num{1n}}); +en = need.exp(e, Ft.below(e, A.Flat.end(f), c, et), Ft.below(Need(e), A.Flat.end(f), c, nt)); +c3 = Nat.add(Need(e), e); +old2 = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}; D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s02, fs, Nt.Res.ret{Nt.Wd.num{0n}, t4}, code2, {==}, (Nt.Wd.num{Ft.Words(z)}, (First(s02, ws, pg, z), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s02, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf3, {==}, K.le.trans(5n, 8n, Nat.mul(pg, Nt.Page.words()), {==}, t8)), ([old2, Nt.Wd.adr{tp}], (zero, (t02, (Ao.cons(Some{old2}, old2, Nt.Wds.cons(Nt.Wds.get(gs5, 4n), Some{Nil{}}), [Nt.Wd.adr{tp}], {==}, Ao.cons(Nt.Wds.get(gs5, 4n), Nt.Wd.adr{tp}, Some{Nil{}}, Nil{}, tt3, {==})), (hl3, Inr{({==}, (Nt.Wd.num{e}, (Ao.fetch(t02, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, ht3, {==}, K.le.trans(1n, e, A.Flat.end(f), K.le.trans(1n, 8n, e, {==}, Am.end.low(ds)), et), i1), ([Nt.Wd.num{Need(e)}], (Nt.Wd.num{e}, (u02, (Ao.cons(ne2, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, en, {==}), (hi3, Inr{({==}, (zero, (u1, ({==}, (Ao.store(u02, f2, Some{Nt.Wd.adr{2n}}, 2n, zero, hu2, {==}, K.le.trans(3n, 8n, A.Flat.end(f2), {==}, K.le.trans(8n, e, A.Flat.end(f2), Am.end.low(ds), et2))), (zero, (u3, ({==}, (Ao.store(u1, g2, Some{Nt.Wd.adr{3n}}, 3n, zero, Ao.flat.with(u02, g2), {==}, K.le.trans(4n, 8n, A.Flat.end(f2), {==}, K.le.trans(8n, e, A.Flat.end(f2), Am.end.low(ds), et2))), (zero, (Placed(u02, f2), ({==}, (Ao.store(u3, g3, Some{Nt.Wd.adr{5n}}, 5n, zero, Ao.flat.with(u1, g3), {==}, K.le.trans(6n, 8n, A.Flat.end(f2), {==}, K.le.trans(8n, e, A.Flat.end(f2), Am.end.low(ds), et2))), ([we, Nt.Wd.adr{c3}], (zero, (v0, (Ao.cons(xe, we, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne2), Some{Nil{}}), [Nt.Wd.adr{c3}], ae, Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne2), Nt.Wd.adr{c3}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.plus{}, xe, ne2, we, Nt.Wd.num{Need(e)}, Some{Nt.Wd.adr{c3}}, ae, en, Ao.plus(e, Need(e), c3, {==}, Ft.below(Nat.add(Need(e), e), A.Flat.end(f2), c2, room))), {==})), (cl2, ([old2, Nt.Wd.adr{tp}, we], (zero, (w0, (Ao.cons(Some{old2}, old2, Nt.Wds.cons(Nt.Wds.get(gs3, 4n), Nt.Wds.cons(xe, Some{Nil{}})), [Nt.Wd.adr{tp}, we], {==}, Ao.cons(Nt.Wds.get(gs3, 4n), Nt.Wd.adr{tp}, Nt.Wds.cons(xe, Some{Nil{}}), [we], tv2, Ao.cons(xe, we, Some{Nil{}}, Nil{}, ae, {==}))), (sc2, ([Nt.Wd.adr{8n}, Nt.Wd.adr{8n}, we, zero, zero], (Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(Some{Nt.Wd.adr{8n}}, Nt.Wds.cons(xe, Some{[zero, zero]})), [Nt.Wd.adr{8n}, we, zero, zero], {==}, Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(xe, Some{[zero, zero]}), [we, zero, zero], {==}, Ao.cons(xe, we, Some{[zero, zero]}, [zero, zero], ae, {==}))), h2)))))))))))))))))))))))))}))))))))}))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s3: Nt.State -> @t3: Nt.State -> @u4: Nt.State -> @v2: Nt.State -> @w3: Nt.State -> @found3: Sweep.found(y, z, fs) -> @+hf3: {Nt.State.flat(s3) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> @+tt3: Wa.Top.is(s3, tp) -> @+hl3: {He.Heal.run(q, Rt.Layout.old(y), tp, First(s3, ws, pg, z), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t3} : Nt.Res} -> @+ht3: {Nt.State.flat(t3) == f : Nt.Wd} -> @+hi3: {Ar.High.run(q, Need(e), t3, fs) == Nt.Res.ret{Nt.Wd.num{e}, u4} : Nt.Res} -> @+hu2: {Nt.State.flat(u4) == f2 : Nt.Wd} -> @+cl2: {Mk.Clear.run(q, e, Nat.add(Need(e), e), Placed(u4, f2), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v2} : Nt.Res} -> @+tv2: Wa.Top.is(v2, tp) -> @+sc2: {Mk.Scan.run(q, Rt.Layout.old(y), tp, e, v2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w3} : Nt.Res} -> @h2: {Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, w3, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t4} : Nt.Res} -> {Sweep.run(1n+q, s3, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t4} : Nt.Res}}(s, t, u, v4, w22, found, hf, tt, hl, {==}, hi, {==}, cl3, top.moves(u, v4, tp, As.moves.trans(u, t22, v4, mt, mv2), top.shift(o, s, u, tp, su, tt)), (%eo : {Mk.Scan.run(q, _, tp, e, v4, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w22} : Nt.Res}; sc3), er3), (Ah.shift.trans(o, s, w22, t4, Ah.shift.trans(o, s, u, w22, su, uw), Ah.shift.of(o, w22, t4, m23)), (is02, ((%Equal.sym(Nat, M.len(vs), n2, tops.len(d0, ds, vs, us, tops)) : {Hp.Mem.words(_, Sp.State.mem(t4), 2n+o) == ns2 : List<&2, Nt.Wd>}; Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n2, Sp.State.mem(t4), 2n+o), Hp.Mem.words(n2, Sp.State.mem(w22), 2n+o), ns2, Ah.moves.words(n2, w22, t4, o, m23), wd2)), saved.all(d0, ds, es, Nt.State.flat(u), ws5, rd, Am.dir.out(ds, ps3, Ws5(Nt.State.flat(u)), Am.out.less(ps3, 0n, e3, 8n, e3, {==}, K.le.refl(e3), out2), in), {\{Tuple: k => _ => k; \{}} : @h23: Sp.And(Wa.Keep(ds, es, ws5, e22), Wa.Up.kept(Nil{}, A.Dir.end(ds), es, ws5, e22)) -> Wa.Keep(ds, es, ws5, e22)}(ups.kept(ds, Nil{}, es, ws5, e22, kept)), vs, us, ns2, tops, noted2))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h32: Wa.Swept(Ups(ds, Nil{}), 8n, Nil{}, ws5, max, A.Dir.end(ds), w22, Wa.Walk.run(q, 8n, 8n, e3, 0n, 0n, w22, fs)) -> Tidied(d0, vs, o, max, s, Sweep.run(1n+q, s, fs))}((%ej : Wa.Swept(xs, 8n, Nil{}, ws5, max, e3, w22, Wa.Walk.run(_, 8n, 8n, e3, 0n, 0n, w22, fs)); Wa.walk.run(xs, y, z, Nat.sub(q, 1n+n3), 8n, e3, pg3, max, tp, fs, fw, cap.mul(Sp.Pages.most(), Nt.State.flat(u), c32), {==}, ups.tops(ds, Nil{}, ds, Nt.State.flat(u), rd, Wa.sub.refl(ds), Unit{}), ups.end(ds, Nil{}), (%Equal.sym(Nat, n3, m6, em) : Sp.Le(1n+Mk.Group(e3), Nat.sub(q, 1n+n3)); L.le([n3, m6, Mk.Group(e3), e3, q, Nat.sub(q, 1n+n3)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{5n}}}}], L.P{L.C{1n}, L.V{2n}}, L.V{5n}, (L.eq.le(n3, m6, em), (hm2, (group.le(e3), (hq2, (L.le.rev(q, Nat.add(n3, 1n+Nat.sub(q, 1n+n3)), ej), {==}))))))), room3, fz, ot, ft, w22, ws5, Nil{}, 8n, 0n, 0n, fl3, top.shift(o, u, w22, tp, uw, top.shift(o, s, u, tp, su, tt)), (+le = {L.eq.le(A.Dir.end(ds), e3, {==}) : Sp.Le(A.Dir.end(ds), e3)}; +e8 = {K.le.trans(8n, A.Dir.end(ds), e3, Am.end.low(ds), le) : Sp.Le(8n, e3)}; ((Unit{}, ({==}, Inl{{==}})), ((Inl{{==}}, K.le.of_zero(Nat.mul(pg3, Nt.Page.words()))), (ups.in(ds, Nil{}, Am.Puts(ps3, Ws5(Nt.State.flat(u))), Am.dir.out(ds, ps3, Ws5(Nt.State.flat(u)), Am.out.less(ps3, 0n, e3, 8n, A.Dir.end(ds), {==}, le, out2), in), Unit{}), (bits2, ( Wa.low.out(ps3, Ws5(Nt.State.flat(u)), pg3, max, Am.out.less(ps3, 0n, e3, 1n, 2n, {==}, K.le.trans(2n, 8n, e3, {==}, e8), out2), Am.out.less(ps3, 0n, e3, 5n, 6n, {==}, K.le.trans(6n, 8n, e3, {==}, e8), out2), {\{Tuple: _ => \{Tuple: _ => \{Tuple: w1 => \{Tuple: _ => \{Tuple: one => most => (+ps = {[Am.Put{5n, Nt.Wd.num{0n}}] : List<&2, Am.Put>}; +pg2 = Nt.Flat.pages(f3); (Af.w.one(pg2, Nat.mul(pg2, Nt.Page.words()), Ws3(f3), ps, (Inr{{==}}, Unit{}), w1), (Am.sets.same(Ws3(f3), 5n, Nt.Wd.num{0n}), (one, most)))); \{}}; \{}}; \{}}; \{}}; \{}} : @h3: A.Flat.is(Nt.Wd.flat{Ws3(f3), Nt.Flat.pages(f3)}, ds, max) -> Wa.Low(Ws5(f3), Nt.Flat.pages(f3), max)}(is3)), Unit{})))))))))); \{}}; \{}} : @sizes22: Sizes(ds, Nt.State.flat(u), q) -> Tidied(d0, vs, o, max, s, Sweep.run(1n+q, s, fs))}((room4, (c4, hq0)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h5: Marked(q, o, A.Dir.end(ds), tp, us, Placed(u, Nt.State.flat(u)), Ws5(Nt.State.flat(u)), Nt.Flat.pages(Nt.State.flat(u)), fs) -> Tidied(d0, vs, o, max, s, Sweep.run(1n+q, s, fs))}(mk)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @found4: Sweep.found(y, z, fs) -> @+sizes3: Sizes(ds, Nt.State.flat(u), q) -> Tidied(d0, vs, o, max, s, Sweep.run(1n+q, s, fs))}(found, (room, (c2, hq)))

def sweep.healed(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), q), +hv: Sp.Le(1n+M.len(vs), q), +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +i0: A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +tt: Wa.Top.is(s, tp), +fh: Ar.High.found(fs), +ey: {Nat.add(M.len(vs), 2n+o) == tp : Nat}, +ep: {Ah.State.pages(First(s, ws, pg, z)) == pages : Nat}, +em: {Sp.State.max(First(s, ws, pg, z)) == max : Nat},
  h: He.Healed(ds, ds, vs, o, max, First(s, ws, pg, z), He.Heal.run(q, 2n+o, tp, First(s, ws, pg, z), fs))) -> Tidied(ds, vs, o, max, s, Sweep.run(1n+q, s, fs)):
  match h:
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, _}}, Tuple{+wd, Inr{Tuple{er, sames}}}}}}}:
      +s1 = First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      (t, (es, (us, (code.full(s, t, y, z, q, tp, ws, pg, fs, found, fz, hf, t8, tt, (%eo : {He.Heal.run(q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}; er)), (Ah.shift.trans(o, s, s1, t, Ah.shift.of(o, s, s1, As.moves.with(s, f1)), sh), (is1, (wd, sames)))))))
    case Tuple{+t, Tuple{+es, Tuple{+us, Tuple{Tuple{+sh, Tuple{+is1, _}}, Tuple{+wd, Inl{Tuple{er, Tuple{+tops, gr}}}}}}}}:
      +s1 = First(s, ws, pg, z)
      +f1 = {Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg} : Nt.Wd}
      +f = Nt.State.flat(t)
      +e = A.Dir.end(es)
      +en = {tops.len(ds, es, vs, us, tops) : {M.len(vs) == M.len(us) : Nat}}
      +c = {As.flat.cap(f, es, max, hm, is1) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
      +et = {Ar.flat.end(f, es, max, is1) : Sp.Le(e, A.Flat.end(f))}
      +nt = {K.le.trans(Need(e), e, A.Flat.end(f), need.le(e, Am.end.low(es)), et) : Sp.Le(Need(e), A.Flat.end(f))}
      +i1 = {(%Equal.sym(Nt.Wd, Nt.State.flat(s1), f1, Ao.flat.with(s, f1)) : A.Is(Nt.Flat.ws(_), 0n, Nt.Wd.num{A.Dir.end(ds)}); Am.is.out([Am.Put{4n, Nt.Wd.num{Ft.Words(z)}}], ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, (Inr{{==}}, Unit{}), i0)) : A.Is(Nt.Flat.ws(Nt.State.flat(s1)), 0n, Nt.Wd.num{A.Dir.end(ds)})}
      +xx = {K.le.trans(1n+max, 1n+Ad2.Most(max), q, Ac.max.most(max), L.le([Ad2.Most(max), q], [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (steps, {==}))) : Sp.Le(1n+max, q)}
      sweep.high(y, z, q, o, tp, pages, max, ds, es, vs, us, s, ws, pg, t, fs, found, hm, steps, fz, ot, ft, eo, hf, t8, tt, (%eo : {He.Heal.run(q, _, tp, s1, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}; er), ends.some(s1, t, ds, es, i1, gr, ends.of(es, f, max, is1)), is1, tops,
        ((%en : {Hp.Mem.words(_, Sp.State.mem(t), 2n+o) == us : List<&2, Nt.Wd>}; wd), ((%en : {Nat.add(_, 2n+o) == tp : Nat}; ey), (Equal.trans(Nat, Ah.State.pages(t), Ah.State.pages(s1), pages, Ah.shift.pages(o, s1, t, sh), ep), (Ft.cap.of(Sp.Pages.most(), pages, pp), (hy, (%en : Sp.Le(1n+_, q); hv)))))),
        Ah.shift.trans(o, s, s1, t, Ah.shift.of(o, s, s1, As.moves.with(s, f1)), sh), et, c, nt,
        Ar.high.run(q, Need(e), es, max, fs, fh, hm, need.ask(Need(e), A.Flat.end(f), c, nt), t, f, {==}, Equal.trans(Nat, Sp.State.max(t), Sp.State.max(s1), max, Ah.shift.max(o, s1, t, sh), em), is1, K.le.trans(1n+max, q, Nat.add(q, Nt.Flat.pages(f)), xx, K.le.add(q, Nt.Flat.pages(f)))))

def heaps.old(+vs: List<&2, Nt.Wd>, +o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, +old: Nat, +eo: {2n+o == old : Nat}, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> Sp.Le(old, tp):
  (_, (ey, _)) = h
  %ey : Sp.Le(old, _)
  %eo : Sp.Le(_, Nat.add(M.len(vs), 2n+o))
  L.le.up(M.len(vs), 2n+o)

def heaps.len(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Nat.add(M.len(vs), 2n+o) == tp : Nat}:
  (_, (a, _)) = h
  a

def heaps.pages(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Ah.State.pages(s) == pages : Nat}:
  (_, (_, (a, _))) = h
  a

def heaps.max(-vs: List<&2, Nt.Wd>, -o: Nat, -tp: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: He.Heaps(vs, o, tp, pages, max, ds, s)) -> {Sp.State.max(s) == max : Nat}:
  (_, (_, (_, (a, _)))) = h
  a

def found.high(-y: Rt.Layout, -z: Nat, -fs: List<&2, Nt.Fun>, h: Sweep.found(y, z, fs)) -> Ar.High.found(fs):
  (_, (_, (a, _))) = h
  a

# LAW: a sweep frees blocks, and the words vs stand for the same after it
def sweep.run(+y: Rt.Layout, +z: Nat, +q: Nat, +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), sure: Sure(y, z, q, o, tp, pages, max, ds, vs, s, ws, pg)) -> Tidied(ds, vs, o, max, s, Sweep.run(1n+q, s, fs)):
  ((+hf, (+i0, (+heaps, fines))), ((+hm, (+pp, (+hy, (+tt, eo0)))), (+fz, hq0))) = sure
  +hq = {hq0 : Sp.Le(Nat.add(M.len(vs), 1n+Ac.Steps(max)), q)}
  +eo = {eo0 : {2n+o == Rt.Layout.old(y) : Nat}}
  +n = M.len(vs)
  +hv = {L.le([n, Ac.Steps(max), q], [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (hq, {==})) : Sp.Le(1n+n, q)}
  +j = Nat.sub(q, 1n+n)
  +ej = {fuel(n, q, hv) : {Nat.add(n, 1n+j) == q : Nat}}
  +cy = {Ft.cap.of(Sp.Pages.most(), pages, pp) : Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words()))}
  +h1 = {firsts.is(vs, o, tp, pages, max, ds, s, ws, pg, z, fz, hf, heaps) : He.Heaps(vs, o, tp, pages, max, ds, First(s, ws, pg, z))}
  sweep.healed(y, z, q, o, tp, pages, max, ds, vs, s, ws, pg, fs, found, hm, L.le([n, Ac.Steps(max), q], [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], L.V{1n}, L.V{2n}, (hq, {==})), hv, pp, hy, fz, heaps.old(vs, o, tp, pages, max, ds, s, Rt.Layout.old(y), eo, heaps), Ft.below(tp, Nat.mul(pages, Nt.Page.words()), cy, hy), eo, hf, i0, (%hf : Sp.Le(8n, A.Flat.end(_)); {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => is0 => K.le.trans(8n, A.Dir.end(ds), A.Flat.end(Nt.State.flat(s)), Am.end.low(ds), Ar.flat.end(Nt.State.flat(s), ds, max, is0)); \{}}; \{}}; \{}}; \{}} : @h2: He.Heaps(vs, o, tp, pages, max, ds, s) -> Sp.Le(8n, A.Flat.end(Nt.State.flat(s)))}(heaps)), tt, found.high(y, z, fs, found), heaps.len(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1), heaps.pages(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1), heaps.max(vs, o, tp, pages, max, ds, First(s, ws, pg, z), h1),
    heal.at(vs, ds, q, j, ej, o, tp, pages, max, First(s, ws, pg, z), fs, K.p2.fst(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs)))), K.p2.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(He.Heal.found(fs), Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs))))), found)), hm, cy, hy,
      L.le([n, Ac.Steps(max), q, j], [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{3n}}}}], L.V{1n}, L.V{3n}, (hq, (L.le.rev(q, Nat.add(n, 1n+j), ej), {==}))), fines, h1))
