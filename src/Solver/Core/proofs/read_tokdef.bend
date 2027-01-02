import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ../../../Theory/proofs/free.bend as Fr
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./read_rel.bend as Rr
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./read_token.bend as Rt
import ./read_tokname.bend as Tn
import ./read_tokmore.bend as Tm
import ../../../Shared/proofs/split.bend as By
import ./read_new.bend as Re
import ../../../Shared/proofs/u32.bend as U3
import ./read_def.bend as Rea
import ./top_nums.bend as Top
import ../../../Shared/shared.bend as Sha
import ../../../Compiler/Prims/proofs/kit.bend as Kit
import ../../../Eval/impl.bend as Imp
import ../../../Theory/live.bend as Liv
import ./read_freeze.bend as Rea2

# A def
# =====

def Dx(count: U32, t: U32, b: U32, o: Bool) -> S.Def:
  S.Def{U32.sub(R.DEFS(), count), t, b, Bool.to_u32(o)}

def put_full(m: St.M, +dn: Nat, +k: U32, -x: S.Def, f: P.Full(S.Def, dn, St.World.defs(St.M.w(m)))) -> P.Full(S.Def, dn, St.World.defs(St.M.w(Ov.With.def(m, k, x)))):
  match m:
    case St.M{_, _, _, _, _, _, _, _, St.World{_, _, +defs, _, _, _, _, _, _, _, _, _}}:
      P.with_full(S.Def, dn, defs, k, x, f)

type Put<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -d: Nat> is Data:
  Put{ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m)}

def as_put(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -d: Nat, b: Ar.Both<St.Ok<Rr.Cx(N, ds, d), w, m>, Rr.Plain(m)>) -> Put<N, ds, w, m, d>:
  match b:
    case Ar.Both{ok, pl}:
      Put{ok, pl}

def tm_solid(-N: Mg.Names, no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Ss.Tm<N, w, t, T>) -> K.Yes(Mg.Term.below(T, 0n)):
  match p:
    case Ss.Tm{p, o}:
      Si.old(N, no, w, t, T, p, o)

def env_put(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, p: Put<N, ds, w, m, d>, tb: Rn.Tb<n, l, N, dn>, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))),
  ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds))), fi: Rr.Firsts<N, w>, sd: Fr.Solid(ds), kn: Rt.KnOk(kp, N, w)) -> Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>:
  match p:
    case Put{ok, pl}:
      Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}

def put_ok(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: U32, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: K.Yes(Mg.Names.has(N, k)), g: {Mg.Names.get(N, k) == K : Mg.Name},
  pt: Ss.Tm<N, w, t, T>, pb: Ss.Tm<N, w, b, v>, ct: K.Yes(S.Ref.is_closed(t)), cb: K.Yes(S.Ref.is_closed(b)),
  ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds))), pl: Rr.Plain(m), lt: K.Yes(U32.is_lt(count, R.DEFS()))) ->
  Put<N, Con{Bk.Def{K, T, v, o}, ds}, w, Ov.With.def(m, k, Dx(count, t, b, o)), d>:
  match pt pb:
    case Ss.Tm{pt, nt} Ss.Tm{pb, nb}:
      +ec = ec
      +c0 = U.U(List.length(&2, Bk.Def, ds))
      %g : Put<N, Con{Bk.Def{_, T, v, o}, ds}, w, Ov.With.def(m, k, Dx(count, t, b, o)), d>
      %Equal.sym(U32, count, c0, ec) : Put<N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, w, Ov.With.def(m, k, Dx(_, t, b, o)), d>
      %By.bool(o, o2 => {Bool.pick(U32, o2, 1, 0) == Bool.to_u32(o2) : U32}, {==}, {==}) : Put<N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), c0), t, b, _}), d>
      as_put(N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), c0), t, b, Bool.pick(U32, o, 1, 0)}), d,
        Rk.ok_def(N, ds, w, d, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, (%ec : K.Yes(U32.is_lt(_, R.DEFS())); lt), fl))

def put_env(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: U32, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: K.Yes(Mg.Names.has(N, k)), g: {Mg.Names.get(N, k) == K : Mg.Name},
  +pt: Ss.Tm<N, w, t, T>, +pb: Ss.Tm<N, w, b, v>, ct: K.Yes(S.Ref.is_closed(t)), cb: K.Yes(S.Ref.is_closed(b)),
  hs: K.Yes(Mg.Name.below(K, 0n)), hv: K.Yes(Mg.Term.below(v, 0n)), +lt: K.Yes(U32.is_lt(count, R.DEFS())), e: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>) ->
  Rt.Env<N, Con{Bk.Def{K, T, v, o}, ds}, w, Ov.With.def(m, k, Dx(count, t, b, o)), n, l, U32.inc(count), d, dn, kp>:
  match e:
    case Rt.Env{_, tb, fd, +pl, +ec, +fl, fi, sd, kn}:
      env_put(N, Con{Bk.Def{K, T, v, o}, ds}, w, Ov.With.def(m, k, Dx(count, t, b, o)), n, l, U32.inc(count), d, dn, kp,
        put_ok(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, K, t, b, o, T, v, hk, g, pt, pb, ct, cb, ec, fl, pl, lt), tb, put_full(m, dn, k, Dx(count, t, b, o), fd),
        (%Equal.sym(U32, count, U.U(List.length(&2, Bk.Def, ds)), ec) : {U32.inc(_) == U.U(1n+List.length(&2, Bk.Def, ds)) : U32}; U3.inc(List.length(&2, Bk.Def, ds))),
        (%Q.below.top(List.length(&2, Bk.Def, ds), fl) : {_ == True{} : Bool}; Q.lt.trans(U.U(List.length(&2, Bk.Def, ds)), R.DEFS(), 4294967295, (%ec : K.Yes(U32.is_lt(_, R.DEFS())); lt), {==})), fi,
        K.and.i(Mg.Name.below(K, 0n), Fr.and.solid(v, ds), hs, K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(ds), hv, sd)), kn)

def def_on(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  c1: Bool, c2: Bool, c3: Bool, +k: U32, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: K.Yes(Mg.Names.has(N, k)), g: {Mg.Names.get(N, k) == K : Mg.Name},
  pt: Ss.Tm<N, w, t, T>, +pb: Ss.Tm<N, w, b, v>, hs: K.Yes(Mg.Name.below(K, 0n)), ct: {S.Ref.is_closed(t) == c1 : Bool}, cb: {S.Ref.is_closed(b) == c2 : Bool}, lt: {U32.is_lt(count, R.DEFS()) == c3 : Bool}) ->
  Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}, Nil{}}}, R.Reader.def(R.Named{Da.na(n), k}, Bool.and(Bool.and(c1, c2), c3), St.st(m), Ar.arr(U32, order), count, Nil{}, Bool.to_u32(o), b, t), d, dn, kp>:
  match c1 c2 c3:
    case False{} _ _:
      Rt.Tk.over{Ov.no(m, n, order, count)}
    case True{} False{} _:
      Rt.Tk.over{Ov.no(m, n, order, count)}
    case True{} True{} False{}:
      Rt.Tk.over{Ov.no(m, n, order, count)}
    case True{} True{} True{}:
      -t2 = Array.set(U32, Ar.arr(U32, order), count, k)
      +t1: Bk.Item = Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}
      +x = Dx(count, t, b, o)
      %Equal.sym(S.St, R.Def.store(St.st(m), k, x), St.st(Ov.With.def(m, k, x)), Ov.store_eq(m, k, x)) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Reader.push(_, Da.na(n), t2, U32.inc(count), Nil{}, 0), d, dn, kp>
      %Equal.sym(Array<U32>, t2, Ar.arr(U32, P.With(U32, order, count, k)), P.set_is(U32, order, count, k)) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Reader.push(St.st(Ov.With.def(m, k, x)), Da.na(n), _, U32.inc(count), Nil{}, 0), d, dn, kp>
      +no = Lb.names_ok(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en))
      Rt.Tk.on{Con{t1, Nil{}}, {==},
        Rt.On{N, Con{Bk.Def{K, T, v, o}, ds}, w, Ov.With.def(m, k, x), n, l, [0], P.With(U32, order, count, k), U32.inc(count), {==},
          put_env(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, K, t, b, o, T, v, hk, g, pt, pb, ct, cb, hs, tm_solid(N, no, w, b, v, pb), lt, en),
          Ar.Both{{==}, Ar.Both{{==}, {==}}}}}

def def_two(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: U32, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: K.Yes(Mg.Names.has(N, k)), g: {Mg.Names.get(N, k) == K : Mg.Name},
  hs: K.Yes(Mg.Name.below(K, 0n)), pb: Ss.Tm<N, w, b, v>, y: Tm.Two<Ss.Tm<N, w, t, T>, Ss.Sk(Con{Bk.Item.defs{ds}, Nil{}}, [0], N, ds, w, l)>) ->
  Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}, Nil{}}}, R.Reader.def(R.Named{Da.na(n), k}, Bool.and(Bool.and(S.Ref.is_closed(t), S.Ref.is_closed(b)), U32.is_lt(count, R.DEFS())), St.st(m), Ar.arr(U32, order), count, Nil{}, Bool.to_u32(o), b, t), d, dn, kp>:
  match y:
    case Tm.Two{pt, _}:
      def_on(N, ds, w, m, n, l, order, count, d, dn, kp, en, S.Ref.is_closed(t), S.Ref.is_closed(b), U32.is_lt(count, R.DEFS()), k, K, t, b, o, T, v, hk, g, pt, pb, hs, {==}, {==}, {==})

def def_one(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: U32, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: K.Yes(Mg.Names.has(N, k)), g: {Mg.Names.get(N, k) == K : Mg.Name},
  hs: K.Yes(Mg.Name.below(K, 0n)), y: Tm.Two<Ss.Tm<N, w, b, v>, Ss.Top<Con{t, [0]}, x => Ss.Tm<N, w, x, T>, r => Ss.Sk(Con{Bk.Item.defs{ds}, Nil{}}, r, N, ds, w, l)>>) ->
  Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}, Nil{}}}, R.Reader.def(R.Named{Da.na(n), k}, Bool.and(Bool.and(S.Ref.is_closed(t), S.Ref.is_closed(b)), U32.is_lt(count, R.DEFS())), St.st(m), Ar.arr(U32, order), count, Nil{}, Bool.to_u32(o), b, t), d, dn, kp>:
  match y:
    case Tm.Two{pb, z}:
      def_two(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, K, t, b, o, T, v, hk, g, hs, pb, Tm.un_top(x => Ss.Tm<N, w, x, T>, r => Ss.Sk(Con{Bk.Item.defs{ds}, Nil{}}, r, N, ds, w, l), t, [0], z))

def named_def(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +K: Mg.Name, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term,
  hs: K.Yes(Mg.Name.below(K, 0n)), +x: Tn.Nd<ds, w, m, l, count, d, dn, kp, K, Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.defs{ds}, Nil{}}}}, Con{b, Con{t, [0]}}, r>) ->
  Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}, Nil{}}}, R.Reader.closed(r, Bool.and(S.Ref.is_closed(t), S.Ref.is_closed(b)), St.st(m), Ar.arr(U32, order), count, Nil{}, Bool.to_u32(o), b, t), d, dn, kp>:
  match x:
    case Tn.Nd.no{+n, eq, z}:
      Rt.Tk.over{Ov.reader_def(Bool.and(Bool.and(S.Ref.is_closed(t), S.Ref.is_closed(b)), U32.is_lt(count, R.DEFS())), m, r, Ov.NamedOut{n, 0, eq, Ov.Out.room{Re.room_no(n, z)}}, order, count, Nil{}, Bool.to_u32(o), b, t)}
    case Tn.Nd.on{+N, +n, +k, eq, +en, +h, +g, sk}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), k}, eq) : Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}, Nil{}}}, R.Reader.def(_, Bool.and(Bool.and(S.Ref.is_closed(t), S.Ref.is_closed(b)), U32.is_lt(count, R.DEFS())), St.st(m), Ar.arr(U32, order), count, Nil{}, Bool.to_u32(o), b, t), d, dn, kp>
      def_one(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, K, t, b, o, T, v, h, g, hs,
        Tm.un_top(x => Ss.Tm<N, w, x, v>, r => Ss.Top<r, x => Ss.Tm<N, w, x, T>, r => Ss.Sk(Con{Bk.Item.defs{ds}, Nil{}}, r, N, ds, w, l)>, b, Con{t, [0]}, sk))

def t_defs(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.defs(its), R.Token.of(12n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.def{Bk.Def{+K, +T, +v, +o}}, Con{Bk.Item.defs{es}, its}} Ss.Top{+x1, +r1, e1, q1, Ss.Top{+x2, +r2, e2, p2, Ss.Top{+x3, +r3, e3, p3, Ss.Top{+x4, +r4, e4, +a, Ar.Both{e5, Ar.Both{e6, e7}}}}}}:
      -t4 = Bool.to_u32(o)
      -t2 = Ar.arr(U32, order)
      -t3 = R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, st)
      -t1: Bk.Item = Bk.Item.defs{Con{Bk.Def{K, T, v, o}, ds}}
      +en = en
      %Equal.sym(List<&2, Bk.Def>, es, ds, e6) : Rt.Tk<Some{Con{Bk.Item.defs{Con{Bk.Def{K, T, v, o}, _}}, its}}, t3, d, dn, kp>
      %Equal.sym(List<&2, Bk.Item>, its, Nil{}, e7) : Rt.Tk<Some{Con{t1, _}}, t3, d, dn, kp>
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, _), d, dn, kp>
      %Equal.sym(U32, x1, t4, q1) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, Con{_, r1}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, Con{t4, _}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, Con{t4, Con{x2, _}}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r3, Con{x4, r4}, e4) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, Con{t4, Con{x2, Con{x3, _}}}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r4, [0], e5) : Rt.Tk<Some{Con{t1, Nil{}}}, R.Token.of(12n, z, St.st(m), Da.na(n), t2, count, Con{t4, Con{x2, Con{x3, Con{x4, _}}}}), d, dn, kp>
      named_def(R.Name.dense(Da.na(n), x4), ds, w, m, l, order, count, d, dn, kp, K, x3, x2, o, T, v,
        Rt.solid_tb(n, l, N, dn, Tn.tb_of(N, ds, w, m, n, l, count, d, dn, kp, en), x4, K, a),
        Tn.nd(N, ds, w, m, n, l, count, d, dn, kp, en, x4, K, a, Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.defs{ds}, Nil{}}}}, Con{x2, Con{x3, [0]}},
          Ss.Top{x2, Con{x3, [0]}, {==}, p2, Ss.Top{x3, [0], {==}, p3, Ar.Both{{==}, Ar.Both{{==}, {==}}}}}))
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Nil{}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.quan{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.nat{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.name{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.names{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.bool{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.term{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, Con{Bk.Item.def{_}, _}} _:
      Rt.Tk.lost{{==}}

# the parts of a def are on the stack

def t_def(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.def(its), R.Token.of(13n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.bool{+I1}, Con{Bk.Item.term{+I2}, Con{Bk.Item.term{+I3}, Con{Bk.Item.name{+I4}, +its}}}} Ss.Top{+x1, +r1, e1, +q1, Ss.Top{+x2, +r2, e2, Ss.Tm{+p2, +o2}, Ss.Top{+x3, +r3, e3, Ss.Tm{+p3, +o3}, Ss.Top{+x4, +r4, e4, +a4, sk}}}}:
      -t2 = Ar.arr(U32, order)
      +t1: Bk.Item = Bk.Item.def{Bk.Def{I4, I3, I2, I1}}
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(13n, z, St.st(m), Da.na(n), t2, count, _), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(13n, z, St.st(m), Da.na(n), t2, count, Con{x1, _}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(13n, z, St.st(m), Da.na(n), t2, count, Con{x1, Con{x2, _}}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r3, Con{x4, r4}, e4) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(13n, z, St.st(m), Da.na(n), t2, count, Con{x1, Con{x2, Con{x3, _}}}), d, dn, kp>
      %Equal.sym(U32, x1, Bool.to_u32(I1), q1) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(13n, z, St.st(m), Da.na(n), t2, count, Con{_, Con{x2, Con{x3, Con{x4, r4}}}}), d, dn, kp>
      Rt.Tk.on{Con{t1, its}, {==}, Rt.On{N, ds, w, m, n, l, Con{Bool.to_u32(I1), Con{x2, Con{x3, Con{x4, r4}}}}, order, count, {==}, en,
        Ss.Top{Bool.to_u32(I1), Con{x2, Con{x3, Con{x4, r4}}}, {==}, {==}, Ss.Top{x2, Con{x3, Con{x4, r4}}, {==}, Ss.Tm{p2, o2}, Ss.Top{x3, Con{x4, r4}, {==}, Ss.Tm{p3, o3}, Ss.Top{x4, r4, {==}, a4, sk}}}}}}
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Nil{}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.quan{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.nat{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.name{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.names{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.bool{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.def{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.defs{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Nil{}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.quan{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.nat{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.name{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.names{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.bool{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.def{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.defs{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Nil{}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.quan{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.nat{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.names{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.bool{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.def{_}, _}}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.defs{_}, _}}}} _:
      Rt.Tk.lost{{==}}
