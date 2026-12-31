# roles: main writes the entries of an offer
# ==========================================
#
# The part of Fun.offer between Rt.ensure and the answer of the writer of blocks: the entry of the offer goes to the stack first, then
# the values of the frame, and the writer gets the free memory before the stack.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../block.bend as Bl
import ../main.bend as Ma
import ../pays.bend as Py
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./tail_run.bend as Tr
import ./block_spec.bend as S
import ./block_items.bend as I
import ./said_put.bend as Sp
import ./offer_count.bend as Oc
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_open.bend as Op

# Words
# -----

def At(+p: Nat) -> Nat:
  Nat.add(Op.Far(), p)

def Flag(+c: Word(24n)) -> Nt.Wd:
  Nt.Wd.num{Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c)))}

# the memory with the entry of the offer, and then with the values
def First(+m: T.Mem(), +p: Nat, +name: U32, +c: Word(24n)) -> T.Mem():
  Lv.Two(m, At(p), Fs.Wd.u32(name), Flag(c))

def All(+rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +p: Nat, +name: U32, +c: Word(24n)) -> T.Mem():
  Lv.Mem(rs, mask, First(m, p, name, c), a, 2n+At(p))

def Top(+rs: Lv.Vals(), +p: Nat) -> Nat:
  Lv.Next(rs, 2n+At(p))

# what the writer gets
def Given(+rs: Lv.Vals(), +p: Nat, +most: Nat) -> T.Mem():
  [Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.adr{Top(rs, p)}, Nt.Wd.adr{At(p)}, Nt.Wd.num{most}]

def Writer(+b: Nat, +q: Nat, +rs: Lv.Vals(), +p: Nat, +most: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.next(Ma.Code.block(b))}, Given(rs, p, most), R.St(m, r, g), fs)

def z.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nat, +p: Nat, +hp: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +f: {Nt.Nat.fits(At(p)) == True{} : Bool}) -> {Nt.State.exp(R.St(m, r, g), Op.Z(n), ls) == Some{Nt.Wd.adr{At(p)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, 5n+n), Some{Nt.Wd.adr{p}}, hp) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{Op.Far()}}) == Some{Nt.Wd.adr{At(p)}} : Maybe<&2, Nt.Wd>}
  O.plus(p, Op.Far(), f)

def z.plus(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nat, +z: Nat, +i: Nat, h: {Nt.State.exp(R.St(m, r, g), Op.Z(n), ls) == Some{Nt.Wd.adr{z}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.plus(Nt.State.exp(R.St(m, r, g), Op.Z(n), ls), i) == Some{Nat.add(i, z)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Op.Z(n), ls), Some{Nt.Wd.adr{z}}, h) : {Nt.Wd.plus(_, i) == Some{Nat.add(i, z)} : Maybe<&2, Nat>}
  {==}

def two.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nat, +z: Nat, +h: {Nt.State.exp(R.St(m, r, g), Op.Z(n), ls) == Some{Nt.Wd.adr{z}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(2n+z) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, r, g), Rt.Plus(Op.Z(n), Rt.N(2n)), ls) == Some{Nt.Wd.adr{2n+z}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Op.Z(n), ls), Some{Nt.Wd.adr{z}}, h) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.adr{2n+z}} : Maybe<&2, Nt.Wd>}
  O.plus(z, 2n, f)

# The run
# -------

def next.ge(+rs: Lv.Vals(), +p: Nat, +end: Nat, +top: Gc.Le(Top(rs, p), end)) -> Gc.Le(2n+At(p), end):
  K.le.trans(2n+At(p), Top(rs, p), end, Lv.next.le(rs, 2n+At(p)), top)

# LEMMA: the code up to the answer w of the writer, which leaves the memory mb
def write.does(+b: Nat, +pays: Py.Pays, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +ls: T.Mem(), +a: Nat, +u: Bool, has: Op.Call.has(Op.Call{ws, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 8n+n : Nat},
  +p: Nat, +rs: Lv.Vals(), +c: Word(24n), +ec: {Word.to_nat(24n, c) == Lv.len(rs) : Nat}, +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 6n+n, Nt.Wd.num{Lv.len(rs)}), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end),
  +top: Gc.Le(Top(rs, p), end), +two: Gc.Le(2n, p), +ae: Gc.Le(2n+Nat.add(Lv.len(rs), a), end), +most: Nat, +hm: {Nt.Mem.get(All(rs, mask, m, a, p, name, c), 38n) == Nt.Wd.num{most} : Nt.Wd}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(), +z: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +steps: Gc.Le(1n+Lv.len(rs), q),
  +w: Nt.Wd, +mb: T.Mem(), +run: {Writer(b, q, rs, p, most, All(rs, mask, m, a, p, name, c), r, g, fs) == Nt.Res.ret{w, R.St(mb, r, g)} : Nt.Res},
  next: Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.adr{Top(rs, p)}), w), R.St(mb, r, g), fs, z)) -> Do.Does(Op.Write(b, pays, n), q, ls, R.St(m, r, g), fs, z):
  match has:
    case Tuple{_, Tuple{_, Tuple{+ik, Tuple{_, Tuple{+iname, Tuple{+im, _}}}}}}:
      +s = {At(p) : Nat}
      +k = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}
      +mA = {Nt.Wds.set(m, s, Fs.Wd.u32(name)) : T.Mem()}
      +mB = First(m, p, name, c)
      +mC = All(rs, mask, m, a, p, name, c)
      +tp = Top(rs, p)
      +ls2 = {Nt.Wds.snoc(ls, Nt.Wd.adr{tp}) : T.Mem()}
      +se = {next.ge(rs, p, end, top) : Gc.Le(2n+s, end)}
      +s1 = {K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se) : Gc.Le(1n+s, end)}
      +s2 = {K.le.trans(2n, p, s, two, L.le.up(Op.Far(), p)) : Gc.Le(2n, s)}
      +fz = {Ft.below(s, end, cap, K.le.trans(s, 2n+s, end, L.le.up(2n, s), se)) : {Nt.Nat.fits(s) == True{} : Bool}}
      +ip2 = {Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, Nt.Wd.adr{tp}, ip) : Of.Is(ls2, 5n+n, Nt.Wd.adr{p})}
      (s, (Fs.Wd.u32(name), (R.St(mA, r, g), (z.plus(m, r, g, ls, n, s, 0n, z.exp(m, r, g, ls, n, p, ip, fz)), (iname, (O.store(m, r, g, end, s, Fs.Wd.u32(name), pg, s1, s2),
        (1n+s, (Flag(c), (R.St(mB, r, g), (z.plus(mA, r, g, ls, n, s, 1n, z.exp(mA, r, g, ls, n, p, ip, fz)), (Oc.flag.is(c, R.St(mA, r, g), 6n+n, ls, (%Equal.sym(Nat, Word.to_nat(24n, c), Lv.len(rs), ec) : {Nt.Wds.get(ls, 6n+n) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; ic)),
          (O.store(mA, r, g, end, 1n+s, Flag(c), pg, se, K.le.trans(2n, s, 1n+s, s2, L.le.up(1n, s))),
            (Lv.Args(Nt.Wd.adr{p}, 2n+s, False{}, a, u, Lv.len(rs), mask), (Nt.Wd.adr{tp}, (R.St(mC, r, g),
              (Gl.cons.to(Nt.Wds.get(ls, 5n+n), Nt.State.exps(R.St(mB, r, g), [Rt.Plus(Op.Z(n), Rt.N(2n)), Op.Frame(n), Rt.L(6n+n), Rt.L(2n+n)], ls), Nt.Wd.adr{p}, [Nt.Wd.adr{2n+s}, k, Nt.Wd.num{Lv.len(rs)}, Fs.Wd.u32(mask)], ip,
                Gl.cons.to(Nt.State.exp(R.St(mB, r, g), Rt.Plus(Op.Z(n), Rt.N(2n)), ls), Nt.State.exps(R.St(mB, r, g), [Op.Frame(n), Rt.L(6n+n), Rt.L(2n+n)], ls), Nt.Wd.adr{2n+s}, [k, Nt.Wd.num{Lv.len(rs)}, Fs.Wd.u32(mask)],
                  two.exp(mB, r, g, ls, n, s, z.exp(mB, r, g, ls, n, p, ip, fz), Ft.below(2n+s, end, cap, se)),
                  Gl.cons.to(Nt.Wds.get(ls, Nat.sub(n, 1n)), Nt.State.exps(R.St(mB, r, g), [Rt.L(6n+n), Rt.L(2n+n)], ls), k, [Nt.Wd.num{Lv.len(rs)}, Fs.Wd.u32(mask)], ik,
                    Gl.cons.to(Nt.Wds.get(ls, 6n+n), Nt.State.exps(R.St(mB, r, g), [Rt.L(2n+n)], ls), Nt.Wd.num{Lv.len(rs)}, [Fs.Wd.u32(mask)], ic, Gl.cons.to(Nt.Wds.get(ls, 2n+n), Some{Nil{}}, Fs.Wd.u32(mask), Nil{}, im, {==}))))),
              (Lv.levels.run(rs, q, b, Nt.Wd.adr{p}, 2n+s, False{}, a, u, mask, mB, r, g, end, pg, cap, fs, found, {==}, top, ae, steps),
                (Given(rs, p, most), (w, (R.St(mb, r, g),
                  (Gl.cons.to(Nt.Wds.get(ls2, 5n+n), Nt.State.exps(R.St(mC, r, g), [Rt.N(0n), Rt.L(8n+n), Op.Z(n), Ma.Low.get(38n)], ls2), Nt.Wd.adr{p}, [Nt.Wd.num{0n}, Nt.Wd.adr{tp}, Nt.Wd.adr{s}, Nt.Wd.num{most}], ip2,
                    Gl.cons.to(Some{Nt.Wd.num{0n}}, Nt.State.exps(R.St(mC, r, g), [Rt.L(8n+n), Op.Z(n), Ma.Low.get(38n)], ls2), Nt.Wd.num{0n}, [Nt.Wd.adr{tp}, Nt.Wd.adr{s}, Nt.Wd.num{most}], {==},
                      Gl.cons.to(Nt.Wds.get(ls2, 8n+n), Nt.State.exps(R.St(mC, r, g), [Op.Z(n), Ma.Low.get(38n)], ls2), Nt.Wd.adr{tp}, [Nt.Wd.adr{s}, Nt.Wd.num{most}], (%len : Of.Is(ls2, _, Nt.Wd.adr{tp}); Of.snoc.new(ls, Nt.Wd.adr{tp})),
                        Gl.cons.to(Nt.State.exp(R.St(mC, r, g), Op.Z(n), ls2), Nt.State.exps(R.St(mC, r, g), [Ma.Low.get(38n)], ls2), Nt.Wd.adr{s}, [Nt.Wd.num{most}], z.exp(mC, r, g, ls2, n, p, ip2, fz),
                          Gl.cons.to(Nt.State.exp(R.St(mC, r, g), Ma.Low.get(38n), ls2), Some{Nil{}}, Nt.Wd.num{most}, Nil{}, Sp.low.exp(mC, r, g, end, pg, ls2, 38n, most, low, hm), {==}))))),
                  (run, next))))))))))))))))))))))

# the way ends as that of the rest does
def write.ends(+b: Nat, +pays: Py.Pays, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +ls: T.Mem(), +a: Nat, +u: Bool, has: Op.Call.has(Op.Call{ws, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 8n+n : Nat}, +p: Nat, +rs: Lv.Vals(), +c: Word(24n), +ec: {Word.to_nat(24n, c) == Lv.len(rs) : Nat}, +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 6n+n, Nt.Wd.num{Lv.len(rs)}), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +top: Gc.Le(Top(rs, p), end), +two: Gc.Le(2n, p), +ae: Gc.Le(2n+Nat.add(Lv.len(rs), a), end), +most: Nat, +hm: {Nt.Mem.get(All(rs, mask, m, a, p, name, c), 38n) == Nt.Wd.num{most} : Nt.Wd}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +steps: Gc.Le(1n+Lv.len(rs), q), +w: Nt.Wd, +mb: T.Mem(), +run: {Writer(b, q, rs, p, most, All(rs, mask, m, a, p, name, c), r, g, fs) == Nt.Res.ret{w, R.St(mb, r, g)} : Nt.Res}, +next: Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.adr{Top(rs, p)}), w), R.St(mb, r, g), fs, z), +x9: Nt.Wd, +us9: T.Mem(), +t9: Nt.State, h9: Tr.Ends(Op.After(b, pays, n), q, Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.adr{Top(rs, p)}), w), R.St(mb, r, g), fs, z, next, x9, us9, t9)) ->
  Tr.Ends(Op.Write(b, pays, n), q, ls, R.St(m, r, g), fs, z, write.does(b, pays, n, ws, f, name, mask, h, ls, a, u, has, len, p, rs, c, ec, ip, ic, m, r, g, end, pg, cap, top, two, ae, most, hm, low, q, fs, z, found, steps, w, mb, run, next), x9, us9, t9):
  match has:
    case Tuple{_, Tuple{_, Tuple{+ik, Tuple{_, Tuple{+iname, Tuple{+im, _}}}}}}:
      h9

# The stack
# ---------

# a word before the stack is not changed
def mem.low(rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +s: Nat, +i: Nat, +lt: Gc.Le(1n+i, s)) -> {Nt.Mem.get(Lv.Mem(rs, mask, m, a, s), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +w = Lv.Put(Lv.Stays(mask, 1n+Lv.len(rest)), Nt.Mem.get(m, 2n+Nat.add(Lv.len(rest), a)))
      +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
      +m2 = {Lv.Two(m, s, w, Nt.Wd.num{0n}) : T.Mem()}
      Equal.trans(Nt.Wd, Nt.Mem.get(Lv.Mem(rest, mask, m2, a, 2n+s), i), Nt.Mem.get(m2, i), Nt.Mem.get(m, i), mem.low(rest, mask, m2, a, 2n+s, i, K.le.trans(1n+i, s, 2n+s, lt, L.le.up(2n, s))),
        Equal.trans(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 1n+s, i, Nt.Wd.num{0n}, Me.ne.gt(1n+s, i, K.le.trans(1n+i, s, 1n+s, lt, L.le.up(1n, s)))), Me.get.other(m, s, i, w, Me.ne.gt(s, i, lt))))

def two.low(+m: T.Mem(), +s: Nat, +w: Nt.Wd, +v: Nt.Wd, +i: Nat, +lt: Gc.Le(1n+i, s)) -> {Nt.Mem.get(Lv.Two(m, s, w, v), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Lv.Two(m, s, w, v), i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 1n+s, i, v, Me.ne.gt(1n+s, i, K.le.trans(1n+i, s, 1n+s, lt, L.le.up(1n, s)))), Me.get.other(m, s, i, w, Me.ne.gt(s, i, lt)))

def all.low(+rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +p: Nat, +name: U32, +c: Word(24n), +i: Nat, +lt: Gc.Le(1n+i, p)) -> {Nt.Mem.get(All(rs, mask, m, a, p, name, c), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +s = {At(p) : Nat}
  +l1 = {K.le.trans(1n+i, p, s, lt, L.le.up(Op.Far(), p)) : Gc.Le(1n+i, s)}
  Equal.trans(Nt.Wd, Nt.Mem.get(All(rs, mask, m, a, p, name, c), i), Nt.Mem.get(First(m, p, name, c), i), Nt.Mem.get(m, i), mem.low(rs, mask, First(m, p, name, c), a, 2n+s, i, K.le.trans(1n+i, s, 2n+s, l1, L.le.up(2n, s))), two.low(m, s, Fs.Wd.u32(name), Flag(c), i, l1))

def same.wd(v: U32) -> {Fs.Wd.u32(v) == S.Wd.u32(v) : Nt.Wd}:
  match v:
    case U32{_}:
      {==}

# the entries that the writer gets
def Stack(+rs: Lv.Vals(), +mask: U32, +name: U32, +c: Word(24n)) -> Lv.Es():
  Lv.Entries(rs, mask, [S.Entry.offer{name, c}])

def next.is(rs: Lv.Vals(), +s: Nat) -> {Lv.Next(rs, s) == Nat.add(Nat.double(Lv.len(rs)), s) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.trans(Nat, Lv.Next(rest, 2n+s), Nat.add(Nat.double(Lv.len(rest)), 2n+s), 2n+Nat.add(Nat.double(Lv.len(rest)), s), next.is(rest, 2n+s),
        L.ring([Nat.double(Lv.len(rest)), s], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}))

def count.is(rs: Lv.Vals(), +mask: U32, +es: Lv.Es()) -> {S.Count(Lv.Entries(rs, mask, es)) == Nat.add(Lv.len(rs), S.Count(es)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, S.Count(Lv.Entries(rest, mask, Con{Lv.Level(Lv.Stays(mask, 1n+Lv.len(rest)), x), es})), Nat.add(Lv.len(rest), 1n+S.Count(es)), 1n+Nat.add(Lv.len(rest), S.Count(es)), count.is(rest, mask, Con{Lv.Level(Lv.Stays(mask, 1n+Lv.len(rest)), x), es}), K.add.succ(Lv.len(rest), S.Count(es)))

# LEMMA: the stack of the writer has one entry more than the frame has values
def stack.count(+rs: Lv.Vals(), +mask: U32, +name: U32, +c: Word(24n)) -> {S.Count(Stack(rs, mask, name, c)) == 1n+Lv.len(rs) : Nat}:
  Equal.trans(Nat, S.Count(Stack(rs, mask, name, c)), Nat.add(Lv.len(rs), 1n), 1n+Lv.len(rs), count.is(rs, mask, [S.Entry.offer{name, c}]), K.add.comm(Lv.len(rs), 1n))

def stack.top(+rs: Lv.Vals(), +mask: U32, +name: U32, +c: Word(24n), +p: Nat) -> {Top(rs, p) == Nat.add(Nat.double(S.Count(Stack(rs, mask, name, c))), At(p)) : Nat}:
  %Equal.sym(Nat, S.Count(Stack(rs, mask, name, c)), 1n+Lv.len(rs), stack.count(rs, mask, name, c)) : {Top(rs, p) == Nat.add(Nat.double(_), At(p)) : Nat}
  Equal.trans(Nat, Top(rs, p), Nat.add(Nat.double(Lv.len(rs)), 2n+At(p)), 2n+Nat.add(Nat.double(Lv.len(rs)), At(p)), next.is(rs, 2n+At(p)),
    L.ring([Nat.double(Lv.len(rs)), At(p)], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}))

# LEMMA: the stack has these entries
def stack.at(+rs: Lv.Vals(), +mask: U32, +name: U32, +c: Word(24n), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +p: Nat, +end: Nat, +free: I.Free(At(p), end, new, old, end), +top: Gc.Le(Top(rs, p), end), +before: Gc.Le(2n+Nat.add(Lv.len(rs), a), p), +h: Lv.Held(rs, m, new, old, a)) ->
  Gc.And(S.Entries.at(Stack(rs, mask, name, c), All(rs, mask, m, a, p, name, c), new, old, At(p), Top(rs, p)), Ah.Keeps(m, new, old, First(m, p, name, c), new, old)):
  +s = {At(p) : Nat}
  +w = Fs.Wd.u32(name)
  +mA = {Nt.Wds.set(m, s, w) : T.Mem()}
  +mB = First(m, p, name, c)
  +se = {next.ge(rs, p, end, top) : Gc.Le(2n+s, end)}
  +k1 = {I.write.keeps(m, s, w, s, end, new, old, end, free, K.le.refl(s), K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se)) : Ah.Keeps(m, new, old, mA, new, old)}
  +k2 = {I.write.keeps(mA, 1n+s, Flag(c), s, end, new, old, end, free, L.le.up(1n, s), se) : Ah.Keeps(mA, new, old, mB, new, old)}
  +bs = {K.le.trans(2n+Nat.add(Lv.len(rs), a), p, s, before, L.le.up(Op.Far(), p)) : Gc.Le(2n+Nat.add(Lv.len(rs), a), s)}
  +gs = {Equal.trans(Nt.Wd, Nt.Mem.get(mB, s), Nt.Mem.get(mA, s), S.Wd.u32(name), Me.get.other(mA, 1n+s, s, Flag(c), Me.ne.gt(1n+s, s, K.le.refl(1n+s))), Equal.trans(Nt.Wd, Nt.Mem.get(mA, s), w, S.Wd.u32(name), Me.get.same(m, s, w), same.wd(name))) : {Nt.Mem.get(mB, s) == S.Wd.u32(name) : Nt.Wd}}
  (Lv.levels.at(rs, mask, [S.Entry.offer{name, c}], mB, new, old, a, s, 2n+s, end, end, free, L.le.up(2n, s), top, bs,
    Lv.held.keep(rs, mA, 1n+s, Flag(c), new, old, a, k2, K.le.trans(2n+Nat.add(Lv.len(rs), a), s, 1n+s, bs, L.le.up(1n, s)), Lv.held.keep(rs, m, s, w, new, old, a, k1, bs, h)),
    ((gs, Me.get.same(mA, 1n+s, Flag(c))), {==})), Ah.keeps.trans(m, new, old, mA, new, old, mB, new, old, k1, k2))
