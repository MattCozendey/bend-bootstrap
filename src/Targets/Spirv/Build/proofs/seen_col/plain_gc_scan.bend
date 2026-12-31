# gc_scan.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_look.bend as Lk0
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_pass.bend as Ps0
import ../../../../../Compiler/Runtime/proofs/gc_pass.bend as Ps
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ./plain_gc_inv.bend as In0
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_scan.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So

def Follow(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk0.Env.call(own9, v, z, Rt.Rt.follow(), k, Nt.Wd.adr{a}, m, top)

def Scan(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk0.Env.call(own9, v, z, Rt.Rt.scan(), k, Nt.Wd.adr{i}, m, top)

def Run(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match v z:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, _} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _}:
      Ps0.Run(own9, u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs)

def After(+own9: Gv9.Low, u: Ps.At, +v: Lk.Env, +z: In.Zone, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match u:
    case Ps.At.first{+a}:
      Run(own9, v, z, Ps.At.second{a, Nt.Mem.get(m, a)}, q, m, top)
    case Ps.At.second{+a, _}:
      Scan(own9, v, z, q, 2n+a, m, top)

def call.run(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> {Scan(own9, v, z, 1n+s, i, m, top) == Run(own9, v, z, Ps.At.first{i}, s, m, top) : Nt.Res}:
  match v z:
    case Lk.Env{_, _, _, _, _, _, _, _} In.Zone{_, _, _, _, _, _, _, _, _, _}:
      {==}

def run.end(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +il: Sp.Le(Ps.At.at(u), Lk.Env.end(v)), +le: Sp.Le(top, Ps.At.at(u))) -> {Run(own9, v, z, u, q, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps0.pass.end(own9, u, q, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, il, le)

def run.plain(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, Ps.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), Ps.At.at(u))) ->
  {Run(own9, v, z, u, q, m, top) == After(own9, u, v, z, q, m, top) : Nt.Res}:
  match v z u fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Ps.At.first{+a} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps0.plain.first(own9, q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, le, no, low9)
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Ps.At.second{+a, +w} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps0.plain.second(own9, q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, le, no, low9)

def ordered(+own9: Gv9.Low, z: In.Zone, fine: In0.Zone.fine(own9, z)) -> Sp.Le(In.Zone.lo(z), In.Zone.hi(z)):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _, _} Tuple{_, Tuple{fn, _}}:
      Wr.fit.le(new, lo, hi, fn)

def run.out(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: In.Zone.out(z, b), +low9: Sp.Le(Gv9.Lo(own9), Ps.At.at(u))) ->
  {Run(own9, v, z, u, q, m, top) == Scan(own9, v, z, q, 1n+Ps.At.at(u), m, top) : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps0.pass.out(own9, u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, t, d, ou, b, w, ord, lb, still, low9)

def run.old(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +two: Sp.Le(Gv9.Lo(own9), Ps.At.at(u)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +call: {Lk0.Env.call(own9, v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, top)} : Nt.Res}, r: In.Zone.in(z, b), +fr9: Gv9.Free(own9, Ps.At.at(u), 1n)) ->
  {Run(own9, v, z, u, q, m, top) == Scan(own9, v, z, q, 1n+Ps.At.at(u), Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), top) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}} Tuple{+r1, +r2}:
      Ps0.pass.old(own9, u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, top, call, K.le.refl(top), fr9)

def run.new(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +two: Sp.Le(Gv9.Lo(own9), Ps.At.at(u)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +call: {Lk0.Env.call(own9, v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, r: In.Zone.in(z, b), +more: Sp.Le(top, y), +ly: Sp.Le(y, Lk.Env.end(v)), +m4: List<&2, Nt.Wd>, +top4: Nat,
  +follow: {Follow(own9, v, z, q, y, Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m4, top4)} : Nt.Res}, +fr9: Gv9.Free(own9, Ps.At.at(u), 1n)) ->
  {Run(own9, v, z, u, q, m, top) == Scan(own9, v, z, q, 1n+Ps.At.at(u), m4, top4) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}} Tuple{+r1, +r2}:
      Ps0.pass.new(own9, u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, y, call, more, ly, m4, top4, follow, fr9)

def follow.plain(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), a)) ->
  {Follow(own9, v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}}:
      Ps0.follow.plain(own9, q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, no, low9)

def follow.out(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: In.Zone.out(z, b), +low9: Sp.Le(Gv9.Lo(own9), a)) ->
  {Follow(own9, v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}}:
      Ps0.follow.out(own9, q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, t, d, ou, b, w, ord, lb, still, low9)

def follow.old(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +two: Sp.Le(Gv9.Lo(own9), a), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +call: {Lk0.Env.call(own9, v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, top)} : Nt.Res}, r: In.Zone.in(z, b), +fr9: Gv9.Free(own9, a, 1n)) ->
  {Follow(own9, v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, to, ou}), top)} : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}} Tuple{+r1, +r2}:
      Ps0.follow.old(own9, q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, top, call, K.le.refl(top), fr9)

def follow.new(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +two: Sp.Le(Gv9.Lo(own9), a), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +call: {Lk0.Env.call(own9, v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, r: In.Zone.in(z, b), +more: Sp.Le(top, y), +ly: Sp.Le(y, Lk.Env.end(v)), +fr9: Gv9.Free(own9, a, 1n)) ->
  {Follow(own9, v, z, 1n+q, a, m, top) == Follow(own9, v, z, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, to, ou}), 1n+y) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}} Tuple{+r1, +r2}:
      Ps0.follow.new(own9, q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, y, call, more, ly, fr9)

def two.of(+own9: Gv9.Low, +z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, fine: In0.Zone.fine(own9, z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +ib: Sp.Le(i, b)) -> Sp.Le(Gv9.Lo(own9), b):
  K.le.trans(Gv9.Lo(own9), i, b, L.fst(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), Lk0.order(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv)), ib)

def Follows(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +j: Nat) -> Type:
  @+h: List<&2, Nt.Wd> -> @+m: List<&2, Nt.Wd> -> @+y: Nat -> @+ns: List<&2, Sp.Spot> -> @+q: Sp.Tree -> @+es: List<&2, Bool> -> @+zs: Sp.Tree -> In.Inv(z, In.Phase{h, m, 1n+y, ns, i, j, q, es, zs}) ->
    Sp.Le(Nat.add(So.Due(q, es), 1n+y), most) -> Sp.Le(i, y) -> Me0.Enough(z, s, 1n+y) -> Me0.Followed(v, z, most, i, j, Follow(own9, v, z, s, y, m, 1n+y))

def follow.case(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +ib: Sp.Le(i, b), +room: Me0.Room(z, v), +enough: Me0.Enough(z, 2n+s, top), +lt: Sp.Le(1n+b, top),
  ca: Lk0.Case(own9, v, z, most, 1n+s, h, m, top, i, j, b), again: Follows(own9, v, z, most, 1n+s, i, j), +zf9: Gv9.Far(own9, z)) -> Me0.Followed(v, z, most, i, j, Follow(own9, v, z, 2n+s, b, m, top)):
  match ca:
    case Inl{(no, _)}:
      (h, (m, (top, (ns, (q, (es, (zs, (follow.plain(own9, v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)), no, two.of(own9, z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib)), (inv, few)))))))))
    case Inr{Inl{(+t, (+d, (+a, (+ou, (w, (o, (la, _)))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      (h, (m, (top, (ns, (q, (es, (zs, (follow.out(own9, v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), t, d, ou, a, w, ordered(own9, z, fine), Lk.near.fits(v, a, top, fv, te, la), o, two.of(own9, z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib)), (inv, few)))))))))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inl{(call, (inv2, (few2, _)))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      (h2, (Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, ou}), (top, (ns2, (q2, (es2, (zs2, (follow.old(own9, v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), two.of(own9, z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, call, r, Gv9.zone.slot(own9, z, h, m, top, ns, i, j, q, es, zs, b, 1n, zf9, inv, ib, lt)), (inv2, few2)))))))))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inr{(+y, (+ty, (call, (+inv2, (few2, _)))))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      +m3 = Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, ou})
      +tf = Lk.within(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room)
      Me0.followed.on(v, z, most, i, j, Follow(own9, v, z, 2n+s, b, m, top), Follow(own9, v, z, 1n+s, y, m3, 1n+y),
        follow.new(own9, v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), two.of(own9, z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, y, call, r, ty, K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), tf), Gv9.zone.slot(own9, z, h, m, top, ns, i, j, q, es, zs, b, 1n, zf9, inv, ib, lt)),
        again(h2, m3, y, ns2, q2, es2, zs2, inv2, few2, K.le.trans(i, b, y, ib, K.le.trans(b, top, y, K.le.trans(b, 1n+b, top, K.le.succ(b, b, K.le.refl(b)), lt), ty)),
          L.lin([In.Zone.hi(z), In.Zone.ens(z), s, top, y], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (enough, (ty, Unit{})), {==})))

def follow.last(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +y: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, 1n+y, ns, i, j, q, es, zs}),
  +few: Sp.Le(Nat.add(So.Due(q, es), 1n+y), most), +iy: Sp.Le(i, y), +room: Me0.Room(z, v), +enough: Me0.Enough(z, 2n+s, 1n+y), l: Me0.Last(Sp.Tree.count(q), i, y), again: Follows(own9, v, z, most, 1n+s, i, j), +zf9: Gv9.Far(own9, z)) -> Me0.Followed(v, z, most, i, j, Follow(own9, v, z, 2n+s, y, m, 1n+y)):
  (+c, (n, +e)) = l
  follow.case(own9, v, z, most, s, h, m, 1n+y, ns, i, j, q, es, zs, y, fv, fine, inv, few, iy, room, enough, K.le.refl(1n+y),
    (%e : Lk0.Case(own9, v, z, most, 1n+s, h, m, 1n+y, i, j, _); Lk0.look(own9, v, z, most, s, h, m, 1n+y, ns, i, j, q, es, zs, c, fv, fine, inv, few, L.eq.le(1n+c, Sp.Tree.count(q), n), room, Me0.deep.of(z, s, 1n+y, enough, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z)))), zf9)
      : Lk0.Case(own9, v, z, most, 1n+s, h, m, 1n+y, i, j, y)), again, zf9)

def follow.run(+own9: Gv9.Low, k: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +i: Nat, +j: Nat, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +room: Me0.Room(z, v), +zf9: Gv9.Far(own9, z)) -> Follows(own9, v, z, most, k, i, j):
  match k:
    case 0n:
      +h => +m => +y => +ns => +q => +es => +zs => inv => few => iy => enough =>
        Me0.follow.few(Me0.Followed(v, z, most, i, j, Follow(own9, v, z, 0n, y, m, 1n+y)), 0n, z, 1n+y, enough, {==}, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))
    case 1n:
      +h => +m => +y => +ns => +q => +es => +zs => inv => few => iy => enough =>
        Me0.follow.few(Me0.Followed(v, z, most, i, j, Follow(own9, v, z, 1n, y, m, 1n+y)), 1n, z, 1n+y, enough, {==}, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))
    case 2n+(+s):
      +h => +m => +y => +ns => +q => +es => +zs => +inv => +few => +iy => +enough =>
        follow.last(own9, v, z, most, s, h, m, y, ns, i, j, q, es, zs, fv, fine, inv, few, iy, room, enough, Me0.last.of(Sp.Tree.count(q), i, y, Me0.ends.at(z, h, m, 1n+y, ns, i, j, q, es, zs, inv), iy), follow.run(own9, 1n+s, v, z, most, i, j, fv, fine, room, zf9), zf9)

def Scanned(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Data:
  Me0.Ends(v, z, most, Scan(own9, v, z, k, i, m, top))

def Next(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +j: Nat) -> Type:
  @+h2: List<&2, Nt.Wd> -> @+m2: List<&2, Nt.Wd> -> @+top2: Nat -> @+ns2: List<&2, Sp.Spot> -> @+q2: Sp.Tree -> @+es2: List<&2, Bool> -> @+zs2: Sp.Tree -> In.Inv(z, In.Phase{h2, m2, top2, ns2, 1n+i, 1n+j, q2, es2, zs2}) ->
    Sp.Le(Nat.add(So.Due(q2, es2), top2), most) -> Scanned(own9, v, z, most, k, 1n+i, m2, top2)

def step.new(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +u: Ps.At, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, q, es, zs}), +room: Me0.Room(z, v), +lt: Sp.Le(1n+Ps.At.at(u), top),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a, ou} : Nt.Wd}, r: In.Zone.in(z, a), +la: Sp.Le(a, top), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +ty: Sp.Le(top, y),
  +call: {Lk0.Env.call(own9, v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, +ly: Sp.Le(y, Lk.Env.end(v)),
  f: Me0.Followed(v, z, most, 1n+Ps.At.at(u), 1n+j, Follow(own9, v, z, 1n+s, y, Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), 1n+y)), next: Next(own9, v, z, most, 1n+s, Ps.At.at(u), j), +zf9: Gv9.Far(own9, z)) -> Me0.Ends(v, z, most, Run(own9, v, z, u, 1n+s, m, top)):
  (+h4, (+m4, (+top4, (+ns4, (+q4, (+es4, (+zs4, (e, (inv4, few4))))))))) = f
  +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
  Me0.onward(v, z, most, Run(own9, v, z, u, 1n+s, m, top), Scan(own9, v, z, 1n+s, 1n+Ps.At.at(u), m4, top4),
    run.new(own9, v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two.of(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, y, call, r, ty, ly, m4, top4, e, Gv9.zone.slot(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), 1n, zf9, inv, K.le.refl(Ps.At.at(u)), lt)),
    next(h4, m4, top4, ns4, q4, es4, zs4, inv4, few4))

def step(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +u: Ps.At, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +room: Me0.Room(z, v), +steps: Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, Ps.At.at(u))),
  +lt: Sp.Le(1n+Ps.At.at(u), top), ca: Lk0.Case(own9, v, z, most, 1n+s, h, m, top, Ps.At.at(u), j, Ps.At.at(u)), plain: In.Inv(z, In.Phase{h, m, top, ns, 1n+Ps.At.at(u), 1n+j, So.Tree.tail(q), So.Flags.tail(es), zs}) -> Sp.Le(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), most) -> Me0.Ends(v, z, most, After(own9, u, v, z, 1n+s, m, top)),
  next: Next(own9, v, z, most, 1n+s, Ps.At.at(u), j), +zf9: Gv9.Far(own9, z)) -> Me0.Ends(v, z, most, Run(own9, v, z, u, 1n+s, m, top)):
  match ca:
    case Inl{(no, mv)}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      Me0.onward(v, z, most, Run(own9, v, z, u, 1n+s, m, top), After(own9, u, v, z, 1n+s, m, top), run.plain(own9, v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), no, two.of(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u)))),
        plain(In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), Me0.few.tail(q, es, top, most, few)))
    case Inr{Inl{(+t, (+d, (+a, (+ou, (w, (o, (la, mv)))))))}}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      Me0.onward(v, z, most, Run(own9, v, z, u, 1n+s, m, top), Scan(own9, v, z, 1n+s, 1n+Ps.At.at(u), m, top), run.out(own9, v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), t, d, ou, a, w, ordered(own9, z, fine), Lk.near.fits(v, a, top, fv, te, la), o, two.of(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u)))),
        next(h, m, top, ns, So.Tree.tail(q), So.Flags.tail(es), zs, In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), Me0.few.tail(q, es, top, most, few)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inl{(call, (inv2, (few2, mv)))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      +m3 = Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou})
      Me0.onward(v, z, most, Run(own9, v, z, u, 1n+s, m, top), Scan(own9, v, z, 1n+s, 1n+Ps.At.at(u), m3, top),
        run.old(own9, v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two.of(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, call, r, Gv9.zone.slot(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), 1n, zf9, inv, K.le.refl(Ps.At.at(u)), lt)),
        next(h2, m3, top, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, top, ns2, Ps.At.at(u), j, q2, es2, zs2, inv2, lt, mv), Me0.few.tail(q2, es2, top, most, few2)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inr{(+y, (+ty, (call, (+inv2, (few2, mv)))))}))))))))))))))}}:
      +i = Ps.At.at(u)
      +m3 = Nt.Wds.set(m2, i, Nt.Wd.ptr{t, d, to, ou})
      +iy = K.le.trans(1n+i, top, y, lt, ty)
      step.new(own9, v, z, most, s, u, h, m, top, ns, j, q, es, zs, fv, fine, inv, room, lt, t, d, ou, a, w, r, la, to, m2, y, ty, call, K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), Lk.within(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room)),
        follow.run(own9, 1n+s, v, z, most, 1n+i, 1n+j, fv, fine, room, zf9)(h2, m3, y, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, inv2, K.le.succ(1n+i, y, iy), mv), Me0.few.tail(q2, es2, 1n+y, most, few2), iy,
          L.lin([In.Zone.hi(z), In.Zone.ens(z), s, i, y], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], (steps, (iy, Unit{})), {==})),
        next, zf9)

def call(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat, e: Me0.Ends(v, z, most, Run(own9, v, z, Ps.At.first{i}, s, m, top))) -> Scanned(own9, v, z, most, 1n+s, i, m, top):
  Me0.onward(v, z, most, Scan(own9, v, z, 1n+s, i, m, top), Run(own9, v, z, Ps.At.first{i}, s, m, top), call.run(own9, v, z, s, i, m, top), e)

def scan.nil(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, es: List<&2, Bool>, +u: Ps.At, fv: Lk.Env.fine(v), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, es, zs}), few: Sp.Le(top, most), +room: Me0.Room(z, v)) -> Me0.Ends(v, z, most, Run(own9, v, z, u, s, m, top)):
  match es:
    case Nil{}:
      +n = Me0.ends.at(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Nil{}, zs, inv)
      (h, (m, (top, (ns, (j, (zs, (run.end(own9, v, z, u, s, m, top, fv, K.le.trans(Ps.At.at(u), top, Lk.Env.end(v), L.le.eq(Ps.At.at(u), top, n), Lk.within(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Nil{}, zs, Lk.Env.end(v), inv, room)), L.eq.le(top, Ps.At.at(u), n)),
        ((%n : In.Inv(z, In.Phase{h, m, top, ns, _, j, Sp.Tree.nil{}, Nil{}, zs}); inv), few))))))))
    case Con{+e, +rest}:
      Empty.absurd(Me0.Ends(v, z, most, Run(own9, v, z, u, s, m, top)), Lk.soon.of(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Con{e, rest}, zs, inv))

def scan.any(+own9: Gv9.Low, c: Nat, tr: Sp.Tree, +es: List<&2, Bool>, u: Ps.At, q: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, tr, es, zs}), +few: Sp.Le(Nat.add(So.Due(tr, es), top), most), +fuel: Me0.Fuel(z, c, Ps.At.at(u), Lk.Env.end(v)), +cq: Sp.Le(c, Me0.Steps(u, q)), +zf9: Gv9.Far(own9, z)) -> Me0.Ends(v, z, most, Run(own9, v, z, u, q, m, top)):
  match c tr u q:
    case 0n +tr0 +u0 +q0:
      Me0.fuel.no(Me0.Ends(v, z, most, Run(own9, v, z, u0, q0, m, top)), z, h, m, top, ns, Ps.At.at(u0), j, tr0, es, zs, 0n, Lk.Env.end(v), inv, fuel, {==})
    case 1n +tr0 +u0 +q0:
      Me0.fuel.no(Me0.Ends(v, z, most, Run(own9, v, z, u0, q0, m, top)), z, h, m, top, ns, Ps.At.at(u0), j, tr0, es, zs, 1n, Lk.Env.end(v), inv, fuel, {==})
    case 2n+(+p) Sp.Tree.nil{} +u0 +q0:
      scan.nil(own9, v, z, most, q0, h, m, top, ns, j, zs, es, u0, fv, inv, few, L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, Ps.At.at(u0))), fuel))
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.first{+a} 1n+(+s):
      +tq = {Sp.Tree.con{x, rest} : Sp.Tree}
      +room = L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.lin([In.Zone.hi(z), In.Zone.ens(z), p, s, a], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}],
        (L.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, a)), fuel), (Me0.steps.two(Ps.At.first{a}, p, s, cq), Unit{})), {==})
      step(own9, v, z, most, s, Ps.At.first{a}, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk0.look(own9, v, z, most, s, h, m, top, ns, a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          Me0.deep.of(z, s, top, K.le.trans(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, a), Nat.add(2n+s, top), enough, L.le.both(2n+s, 2n+s, a, top, K.le.refl(2n+s), K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), lt))), Lk.within(z, h, m, top, ns, a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z)))), zf9),
        inv2 => few2 => scan.any(own9, 1n+p, rest, So.Flags.tail(es), Ps.At.second{a, Nt.Mem.get(m, a)}, 1n+s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, Me0.fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), Me0.steps.two(Ps.At.first{a}, p, s, cq), zf9),
        +h2 => +m2 => +top2 => +ns2 => +q2 => +es2 => +zs2 => inv2 => few2 => call(own9, v, z, most, s, 1n+a, m2, top2, scan.any(own9, 1n+p, q2, es2, Ps.At.first{1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, Me0.fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), Me0.steps.two(Ps.At.first{a}, p, s, cq), zf9)), zf9)
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.second{+a, +w} 1n+(+s):
      +tq = {Sp.Tree.con{x, rest} : Sp.Tree}
      +room = L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, 1n+a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.lin([In.Zone.hi(z), In.Zone.ens(z), p, s, 1n+a], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}],
        (L.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, 1n+a)), fuel), (Me0.steps.two(Ps.At.second{a, w}, p, s, cq), Unit{})), {==})
      step(own9, v, z, most, s, Ps.At.second{a, w}, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk0.look(own9, v, z, most, s, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          Me0.deep.of(z, s, top, K.le.trans(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, 1n+a), Nat.add(2n+s, top), enough, L.le.both(2n+s, 2n+s, 1n+a, top, K.le.refl(2n+s), K.le.trans(1n+a, 1n+1n+a, top, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), lt))), Lk.within(z, h, m, top, ns, 1n+a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z)))), zf9),
        inv2 => few2 => call(own9, v, z, most, s, 2n+a, m, top, scan.any(own9, 1n+p, rest, So.Flags.tail(es), Ps.At.first{2n+a}, s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, Me0.fuel.next(z, 1n+p, 1n+a, Lk.Env.end(v), fuel), Me0.steps.two(Ps.At.second{a, w}, p, s, cq), zf9)),
        +h2 => +m2 => +top2 => +ns2 => +q2 => +es2 => +zs2 => inv2 => few2 => call(own9, v, z, most, s, 1n+1n+a, m2, top2, scan.any(own9, 1n+p, q2, es2, Ps.At.first{1n+1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, Me0.fuel.next(z, 1n+p, 1n+a, Lk.Env.end(v), fuel), Me0.steps.two(Ps.At.second{a, w}, p, s, cq), zf9)), zf9)
    case 2n+(+p) Sp.Tree.con{_, _} +u0 0n:
      Me0.steps.no(Me0.Ends(v, z, most, Run(own9, v, z, u0, 0n, m, top)), u0, p, cq)
    case 2n+_ Sp.Tree.leaf{+x} +u0 +q0:
      Empty.absurd(Me0.Ends(v, z, most, Run(own9, v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.leaf{x}, es, zs, inv))
    case 2n+_ Sp.Tree.cell{+t, +d, +ks} +u0 +q0:
      Empty.absurd(Me0.Ends(v, z, most, Run(own9, v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.cell{t, d, ks}, es, zs, inv))

def scan.run(+own9: Gv9.Low, k: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +fuel: Me0.Fuel(z, k, i, Lk.Env.end(v)), +zf9: Gv9.Far(own9, z)) -> Scanned(own9, v, z, most, k, i, m, top):
  match k:
    case 0n:
      Me0.fuel.no(Scanned(own9, v, z, most, 0n, i, m, top), z, h, m, top, ns, i, j, q, es, zs, 0n, Lk.Env.end(v), inv, fuel, {==})
    case 1n+(+p):
      call(own9, v, z, most, p, i, m, top, scan.any(own9, 1n+p, q, es, Ps.At.first{i}, p, v, z, most, h, m, top, ns, j, zs, fv, fine, inv, few, fuel, K.le.refl(1n+p), zf9))
