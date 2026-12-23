# Naive: the spines of a def
# ==========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes4.bend as L
import ./mask.bend as Mk
import ./kwb.bend as Kb
import ./state.bend as S

# Spines
# ------

def is_of(p: Nv.Spine) -> Bool:
  match p:
    case Nv.Spine.of{_, _, _}:
      True{}
    case Nv.Spine.none{}:
      False{}

def pk(p: Nv.Spine) -> List<&2, Word(8n)>:
  match p:
    case Nv.Spine.of{k, _, _}:
      k
    case Nv.Spine.none{}:
      Nil{}

def pl(p: Nv.Spine) -> List<&2, Bool>:
  match p:
    case Nv.Spine.of{_, ds, _}:
      ds
    case Nv.Spine.none{}:
      Nil{}

def pr(p: Nv.Spine) -> Nat:
  match p:
    case Nv.Spine.of{_, _, r}:
      r
    case Nv.Spine.none{}:
      0n

def none.no(-X: Type, -k: List<&2, Word(8n)>, -n: List<&2, Bool>, -r: Nat, e: {Nv.Spine.none{} == Nv.Spine.of{k, n, r} : Nv.Spine}) -> X:
  K.ff(X, Equal.cong(Nv.Spine, Bool, p => is_of(p), Nv.Spine.none{}, Nv.Spine.of{k, n, r}, e))

def is_con(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def zero.no(-X: Type, -k: List<&2, Word(8n)>, -r: Nat, -j: List<&2, Word(8n)>, -d: Bool, -b: List<&2, Bool>, -s: Nat, e: {Nv.Spine.of{k, Nil{}, r} == Nv.Spine.of{j, Con{d, b}, s} : Nv.Spine}) -> X:
  K.ff(X, Equal.cong(Nv.Spine, Bool, p => is_con(pl(p)), Nv.Spine.of{k, Nil{}, r}, Nv.Spine.of{j, Con{d, b}, s}, e))

# more arguments are to come
def goes(p: Nv.Spine) -> Bool:
  match p:
    case Nv.Spine.of{_, _, 1n+_}:
      True{}
    case Nv.Spine.of{_, _, 0n}:
      False{}
    case Nv.Spine.none{}:
      False{}

# the spine of an application, from the one of its function
type RP<-pf: Nv.Spine, -p: Nv.Spine, -dead: Bool> is Data:
  RP.of{k: List<&2, Word(8n)>, b: List<&2, Bool>, r: Nat, ef: {pf == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}, ep: {p == Nv.Spine.of{k, Con{dead, b}, r} : Nv.Spine}}
  RP.no{ef: {goes(pf) == False{} : Bool}, ep: {p == Nv.Spine.none{} : Nv.Spine}}

def AO(+dead: Bool, of: Nv.Out, ox: Nv.Out) -> Nv.Out:
  Nv.App.out(None{}, Nv.Call.run{}, dead, Nil{}, of, ox)

def rp(of: Nv.Out, ox: Nv.Out, -dead: Bool) -> RP<S.spn(of), S.spn(AO(dead, of, ox)), dead>:
  match of ox:
    case Nv.Out{_, _, _, _, Nv.Spine.of{+k, +b, 1n+r}} Nv.Out{_, _, _, _, _}:
      RP.of{k, b, r, {==}, {==}}
    case Nv.Out{_, _, _, _, Nv.Spine.of{_, _, 0n}} Nv.Out{_, _, _, _, _}:
      RP.no{{==}, {==}}
    case Nv.Out{_, _, _, _, Nv.Spine.none{}} Nv.Out{_, _, _, _, _}:
      RP.no{{==}, {==}}

# Terms that are no spine
# -----------------------

def NS(-o: Nv.Out) -> Data:
  {S.spn(o) == Nv.Spine.none{} : Nv.Spine}

def ns.var(i: Nat, t: Maybe<&2, Bool>) -> NS(Nv.Var.out(i, t)):
  match t:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def ns.ann(x: Nv.Out) -> NS(Nv.Ann.out(x)):
  match x:
    case Nv.Out{_, _, _, _, _}:
      {==}

def ns.dead(has: Bool, -sf: List<&2, Bool>, -cf: Cd.Code, -sv: List<&2, Bool>, -rv: Cd.Code) -> NS(Nv.Let.dead(has, sf, cf, sv, rv)):
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

def ns.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out) -> NS(Nv.Let.out(q, v, f)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      ns.dead(Nv.Mask.head(sf), sf, cf, sv, rv)
    case Bk.Quan.Q1{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Bk.Quan.Q2{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def ns.min(a: Nv.Out, b: Nv.Out) -> NS(Nv.Min.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def ns.rwt(a: Nv.Out, b: Nv.Out) -> NS(Nv.Rwt.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def ns.tup.of(c: Maybe<&2, Cd.Val>, -q: Bk.Quan, -sa: List<&2, Bool>, -ca: Cd.Code, -ra: Cd.Code, -sb: List<&2, Bool>, -cb: Cd.Code, -rb: Cd.Code) -> NS(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb)):
  match c:
    case Some{_}:
      {==}
    case None{}:
      {==}

def ns.tup(a: Nv.Out, b: Nv.Out, +q: Bk.Quan) -> NS(Nv.Tup.out(q, a, b)):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      ns.tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb)

def ns.lam(b: Nv.Out, -q: Bk.Quan) -> NS(Nv.Lam.out(None{}, Nil{}, q, b)):
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def ns.prj(b: Nv.Out) -> NS(Nv.Prj.out(None{}, Nil{}, b)):
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def ns.mat(a: Nv.Out, b: Nv.Out, -o: Nv.Mode, -k: List<&2, Word(8n)>) -> NS(Nv.Mat.out(None{}, Nil{}, o, k, a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def ns.arg(t: Maybe<&2, Bool>, of: Nv.Out, -v: Nat, -ox: Nv.Out, -dead: Bool) -> NS(Nv.App.out(None{}, Mk.cva(v, t), dead, Nil{}, of, ox)):
  match t of:
    case Some{_} Nv.Out{_, _, _, _, _}:
      {==}
    case None{} Nv.Out{_, _, _, _, _}:
      {==}

def apps(u: Bk.Term) -> Bool:
  match u:
    case Bk.Term.App{_, _, _}:
      True{}
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def nsp(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, h: {apps(u) == False{} : Bool}) -> NS(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})):
  match u:
    case Bk.Term.App{+q, +f, +x}:
      K.ft(NS(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})), h)
    case Bk.Term.Ref{+k}:
      K.ft(NS(Nv.Term.out(sg, Bk.Term.Ref{k}, tn, None{}, None{}, Nil{})), h)
    case Bk.Term.Var{+i}:
      ns.var(i, List.get(&2, Bool, tn, i))
    case Bk.Term.Ann{+x, _}:
      ns.ann(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Let{+q, +v, +f}:
      ns.let(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}))
    case Bk.Term.Min{+a, +b}:
      ns.min(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))
    case Bk.Term.Rwt{+a, _, +b}:
      ns.rwt(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +a, +b}:
      ns.tup(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{}), q)
    case Bk.Term.Lam{+q, +b}:
      ns.lam(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), L.arg0()), tn}, None{}, None{}, Nv.Lam.rest(L.arg0())), q)
    case Bk.Term.Prj{+h1}:
      ns.prj(Nv.Term.out(sg, h1, tn, None{}, None{}, Nv.Prj.rest(L.arg0())))
    case Bk.Term.Mat{+k, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      ns.mat(Nv.Term.out(sg, a, tn, None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(sg, m, tn, None{}, None{}, Nv.Mat.miss(o, L.arg0())), o, k)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}

# Terms that are a spine
# ----------------------

type SV<-sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -tn: List<&2, Bool>, -p: Nv.Spine> is Data:
  SV.ref{k: List<&2, Word(8n)>, m: Nat, eu: {Bk.Term.Ref{k} == u : Bk.Term}, eg: {Nm.Trie.get(Nv.Sig, k, sg) == Some{Nv.Sig.fun{m}} : Maybe<&2, Nv.Sig>}, ep: {p == Nv.Spine.of{k, Nil{}, m} : Nv.Spine}}
  SV.app{q: Bk.Quan, f: Bk.Term, x: Bk.Term, k: List<&2, Word(8n)>, b: List<&2, Bool>, r: Nat, eu: {Bk.Term.App{q, f, x} == u : Bk.Term}, em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn) == Nv.Call.run{} : Nv.Call},
    ef: {S.spn(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})) == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}, ep: {p == Nv.Spine.of{k, Con{Cd.Quan.is_dead(q), b}, r} : Nv.Spine}}
  SV.none{ep: {p == Nv.Spine.none{} : Nv.Spine}}

def sv.ref(g: Maybe<&2, Nv.Sig>, +k: List<&2, Word(8n)>, -sg: Nm.Trie<Nv.Sig>, -tn: List<&2, Bool>, eg: {Nm.Trie.get(Nv.Sig, k, sg) == g : Maybe<&2, Nv.Sig>}) -> SV<sg, Bk.Term.Ref{k}, tn, S.spn(Nv.Ref.out(k, g))>:
  match g:
    case Some{Nv.Sig.fun{+m}}:
      SV.ref{k, m, {==}, eg, {==}}
    case Some{Nv.Sig.run{}}:
      SV.none{{==}}
    case None{}:
      SV.none{{==}}

# the code of an application whose parts run first
def app.run(+sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn) == Nv.Call.run{} : Nv.Call}) ->
  {AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})) == Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{}) : Nv.Out}:
  +tk = El.Term.takes(El.Term.head(f))
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn), Nv.Call.run{}, em) :
    {AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})) == Nv.App.out(None{}, _, Cd.Quan.is_dead(q), Nil{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(_, None{}), Some{tk}, Nv.Call.args(_, Nil{})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})) : Nv.Out}
  %Equal.sym(Nv.Out, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Kb.out.hd(f, sg, tn, None{}, Nil{})) :
    {AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})) == Nv.App.out(None{}, Nv.Call.run{}, Cd.Quan.is_dead(q), Nil{}, _, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})) : Nv.Out}
  {==}

def app.arg(+sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +v: Nat, +t: Maybe<&2, Bool>, em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn) == Mk.cva(v, t) : Nv.Call}) -> NS(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})):
  +tk = El.Term.takes(El.Term.head(f))
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn), Mk.cva(v, t), em) :
    NS(Nv.App.out(None{}, _, Cd.Quan.is_dead(q), Nil{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(_, None{}), Some{tk}, Nv.Call.args(_, Nil{})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))
  ns.arg(t, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Mk.cva(v, t), None{}), Some{tk}, Nv.Call.args(Mk.cva(v, t), Nil{})), v, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), Cd.Quan.is_dead(q))

def sv.run(+sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn) == Nv.Call.run{} : Nv.Call}, -p: Nv.Spine, r: RP<S.spn(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), p, Cd.Quan.is_dead(q)>) -> SV<sg, Bk.Term.App{q, f, x}, tn, p>:
  match r:
    case RP.of{+k, +b, +r0, ef, ep}:
      SV.app{q, f, x, k, b, r0, {==}, em, ef, ep}
    case RP.no{ef, ep}:
      SV.none{ep}

def sv.app(+sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, c: Mk.CV<El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn>) -> SV<sg, Bk.Term.App{q, f, x}, tn, S.spn(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{}))>:
  match c:
    case Mk.CV.run{+e, _}:
      %app.run(sg, tn, q, f, x, e) : SV<sg, Bk.Term.App{q, f, x}, tn, S.spn(_)>
      sv.run(sg, tn, q, f, x, e, S.spn(AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), rp(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), Cd.Quan.is_dead(q)))
    case Mk.CV.arg{+v, +t, ex, ek, eg, er, e}:
      SV.none{app.arg(sg, tn, q, f, x, v, t, e)}

def sv(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>) -> SV<sg, u, tn, S.spn(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{}))>:
  match u:
    case Bk.Term.App{+q, +f, +x}:
      sv.app(sg, tn, q, f, x, Mk.cv(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn))
    case Bk.Term.Ref{+k}:
      sv.ref(Nm.Trie.get(Nv.Sig, k, sg), k, sg, tn, {==})
    case Bk.Term.Var{+z0}:
      SV.none{nsp(Bk.Term.Var{z0}, sg, tn, {==})}
    case Bk.Term.Ann{+z0, +z1}:
      SV.none{nsp(Bk.Term.Ann{z0, z1}, sg, tn, {==})}
    case Bk.Term.Let{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Let{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Typ{+z0}:
      SV.none{nsp(Bk.Term.Typ{z0}, sg, tn, {==})}
    case Bk.Term.Min{+z0, +z1}:
      SV.none{nsp(Bk.Term.Min{z0, z1}, sg, tn, {==})}
    case Bk.Term.All{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.All{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Lam{+z0, +z1}:
      SV.none{nsp(Bk.Term.Lam{z0, z1}, sg, tn, {==})}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Sig{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Tup{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Prj{+z0}:
      SV.none{nsp(Bk.Term.Prj{z0}, sg, tn, {==})}
    case Bk.Term.Enu{+z0}:
      SV.none{nsp(Bk.Term.Enu{z0}, sg, tn, {==})}
    case Bk.Term.Lab{+z0}:
      SV.none{nsp(Bk.Term.Lab{z0}, sg, tn, {==})}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Mat{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Efq{}:
      SV.none{nsp(Bk.Term.Efq{}, sg, tn, {==})}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Eql{z0, z1, z2}, sg, tn, {==})}
    case Bk.Term.Rfl{}:
      SV.none{nsp(Bk.Term.Rfl{}, sg, tn, {==})}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      SV.none{nsp(Bk.Term.Rwt{z0, z1, z2}, sg, tn, {==})}

# The def that a spine calls
# --------------------------

def SGT(-sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, +b: List<&2, Bool>, -r: Nat) -> Data:
  {Nm.Trie.get(Nv.Sig, k, sg) == Some{Nv.Sig.fun{Nat.add(S.bln(b), r)}} : Maybe<&2, Nv.Sig>}

def spg.ref(g: Maybe<&2, Nv.Sig>, +k0: List<&2, Word(8n)>, -sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, -b: List<&2, Bool>, -r: Nat, eg: {Nm.Trie.get(Nv.Sig, k0, sg) == g : Maybe<&2, Nv.Sig>}, +h: {S.spn(Nv.Ref.out(k0, g)) == Nv.Spine.of{k, b, r} : Nv.Spine}) -> SGT(sg, k, b, r):
  match g:
    case Some{Nv.Sig.fun{+m}}:
      %Equal.cong(Nv.Spine, List<&2, Word(8n)>, p => pk(p), Nv.Spine.of{k0, Nil{}, m}, Nv.Spine.of{k, b, r}, h) : SGT(sg, _, b, r)
      %Equal.cong(Nv.Spine, List<&2, Bool>, p => pl(p), Nv.Spine.of{k0, Nil{}, m}, Nv.Spine.of{k, b, r}, h) : SGT(sg, k0, _, r)
      %Equal.cong(Nv.Spine, Nat, p => pr(p), Nv.Spine.of{k0, Nil{}, m}, Nv.Spine.of{k, b, r}, h) : SGT(sg, k0, Nil{}, _)
      eg
    case Some{Nv.Sig.run{}}:
      none.no(SGT(sg, k, b, r), k, b, r, h)
    case None{}:
      none.no(SGT(sg, k, b, r), k, b, r, h)

def spg.run(-sg: Nm.Trie<Nv.Sig>, -pf: Nv.Spine, -p: Nv.Spine, +d: Bool, -k: List<&2, Word(8n)>, -b: List<&2, Bool>, -r: Nat, w: RP<pf, p, d>, h: {p == Nv.Spine.of{k, b, r} : Nv.Spine},
  ih: @+k2: List<&2, Word(8n)> -> @+b2: List<&2, Bool> -> @+r2: Nat -> @h2: {pf == Nv.Spine.of{k2, b2, r2} : Nv.Spine} -> SGT(sg, k2, b2, r2)) -> SGT(sg, k, b, r):
  match w:
    case RP.of{+k0, +b0, +r0, ef, ep}:
      +e = {Equal.trans(Nv.Spine, Nv.Spine.of{k0, Con{d, b0}, r0}, p, Nv.Spine.of{k, b, r}, Equal.sym(Nv.Spine, p, Nv.Spine.of{k0, Con{d, b0}, r0}, ep), h) : {Nv.Spine.of{k0, Con{d, b0}, r0} == Nv.Spine.of{k, b, r} : Nv.Spine}}
      %Equal.cong(Nv.Spine, List<&2, Word(8n)>, z => pk(z), Nv.Spine.of{k0, Con{d, b0}, r0}, Nv.Spine.of{k, b, r}, e) : SGT(sg, _, b, r)
      %Equal.cong(Nv.Spine, List<&2, Bool>, z => pl(z), Nv.Spine.of{k0, Con{d, b0}, r0}, Nv.Spine.of{k, b, r}, e) : SGT(sg, k0, _, r)
      %Equal.cong(Nv.Spine, Nat, z => pr(z), Nv.Spine.of{k0, Con{d, b0}, r0}, Nv.Spine.of{k, b, r}, e) : SGT(sg, k0, Con{d, b0}, _)
      %K.add_succ(S.bln(b0), r0) : {Nm.Trie.get(Nv.Sig, k0, sg) == Some{Nv.Sig.fun{_}} : Maybe<&2, Nv.Sig>}
      ih(k0, b0, 1n+r0, ef)
    case RP.no{ef, ep}:
      none.no(SGT(sg, k, b, r), k, b, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, p, Nv.Spine.of{k, b, r}, Equal.sym(Nv.Spine, p, Nv.Spine.none{}, ep), h))

def spg.app(+sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, -k: List<&2, Word(8n)>, -n: List<&2, Bool>, -r: Nat, c: Mk.CV<El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn>, h: {S.spn(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})) == Nv.Spine.of{k, n, r} : Nv.Spine},
  ih: @+k2: List<&2, Word(8n)> -> @+n2: List<&2, Bool> -> @+r2: Nat -> @h2: {S.spn(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})) == Nv.Spine.of{k2, n2, r2} : Nv.Spine} -> SGT(sg, k2, n2, r2)) -> SGT(sg, k, n, r):
  match c:
    case Mk.CV.run{+e, _}:
      spg.run(sg, S.spn(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), S.spn(AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Cd.Quan.is_dead(q), k, n, r, rp(Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), Cd.Quan.is_dead(q)),
        Equal.trans(Nv.Spine, S.spn(AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), S.spn(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})), Nv.Spine.of{k, n, r}, Equal.cong(Nv.Out, Nv.Spine, o => S.spn(o), AO(Cd.Quan.is_dead(q), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{}), app.run(sg, tn, q, f, x, e)), h), ih)
    case Mk.CV.arg{+v, +t, ex, ek, eg, er, e}:
      none.no(SGT(sg, k, n, r), k, n, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, S.spn(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})), Nv.Spine.of{k, n, r}, Equal.sym(Nv.Spine, S.spn(Nv.Term.out(sg, Bk.Term.App{q, f, x}, tn, None{}, None{}, Nil{})), Nv.Spine.none{}, app.arg(sg, tn, q, f, x, v, t, e)), h))

def spg.no(+u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, -k: List<&2, Word(8n)>, -n: List<&2, Bool>, -r: Nat, ha: {apps(u) == False{} : Bool}, h: {S.spn(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})) == Nv.Spine.of{k, n, r} : Nv.Spine}) -> SGT(sg, k, n, r):
  none.no(SGT(sg, k, n, r), k, n, r, Equal.trans(Nv.Spine, Nv.Spine.none{}, S.spn(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})), Nv.Spine.of{k, n, r}, Equal.sym(Nv.Spine, S.spn(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})), Nv.Spine.none{}, nsp(u, sg, tn, ha)), h))

# k is a function that takes the arguments
def spg(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, -k: List<&2, Word(8n)>, -n: List<&2, Bool>, -r: Nat, h: {S.spn(Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})) == Nv.Spine.of{k, n, r} : Nv.Spine}) -> SGT(sg, k, n, r):
  match u:
    case Bk.Term.App{+q, +f, +x}:
      spg.app(sg, tn, q, f, x, k, n, r, Mk.cv(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, tn), h, k2 => n2 => r2 => h2 => spg(f, sg, tn, k2, n2, r2, h2))
    case Bk.Term.Ref{+k0}:
      spg.ref(Nm.Trie.get(Nv.Sig, k0, sg), k0, sg, k, n, r, {==}, h)
    case Bk.Term.Var{+z0}:
      spg.no(Bk.Term.Var{z0}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Ann{+z0, +z1}:
      spg.no(Bk.Term.Ann{z0, z1}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      spg.no(Bk.Term.Let{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Typ{+z0}:
      spg.no(Bk.Term.Typ{z0}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Min{+z0, +z1}:
      spg.no(Bk.Term.Min{z0, z1}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      spg.no(Bk.Term.All{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Lam{+z0, +z1}:
      spg.no(Bk.Term.Lam{z0, z1}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      spg.no(Bk.Term.Sig{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      spg.no(Bk.Term.Tup{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Prj{+z0}:
      spg.no(Bk.Term.Prj{z0}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Enu{+z0}:
      spg.no(Bk.Term.Enu{z0}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Lab{+z0}:
      spg.no(Bk.Term.Lab{z0}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      spg.no(Bk.Term.Mat{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Efq{}:
      spg.no(Bk.Term.Efq{}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      spg.no(Bk.Term.Eql{z0, z1, z2}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Rfl{}:
      spg.no(Bk.Term.Rfl{}, sg, tn, k, n, r, {==}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      spg.no(Bk.Term.Rwt{z0, z1, z2}, sg, tn, k, n, r, {==}, h)

