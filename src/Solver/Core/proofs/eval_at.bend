import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./kind_way.bend as KW
import ../../../Shared/proofs/split.bend as By

# The machine at a head
# =====================

# The end
# -------

def end_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +t0: U32, +T0: Bk.Term, -r: S.St & U32, p0: St.Is(c, w, t0, T0), s: J.Got(c, w, m, T0, r)) -> J.Stepped<c, w, m, T0, E.End.of(r, t0)>:
  match s:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, +pt, _, +p, +q}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Stepped<c, w, m, T0, E.End.of(_, t0)>
      J.stepped_later(c, w, m, w2, m2, T0, E.End.of((St.st(m2), t), t0), la,
        {\{False: \{Es.Kept: m23 => e3 => ok3 => el => em => eo => ed => (+la3 = Es.same_later(w2, m2, m23, el, em, eo, ed); %Equal.sym(S.St, E.Weak.keep(St.st(m2), t0, t), St.st(m23), e3) : J.Stepped<c, w2, m2, T0, E.Job.done{_, t}>; J.Stepped{w2, m23, ok3, la3, J.Jobs.done{t, T, {==}, pt, p, Sl.may_later(w2, m2, w2, m23, J.Runs(c, T0, T), la3, q)}}); \{}}; \{True: \{Es.Kept: +m23 => e3 => +ok3 => el => em => eo => ed => (+la3 = Es.same_later(w2, m2, m23, el, em, eo, ed); %Equal.sym(S.St, E.Weak.keep(St.st(m2), t0, t), St.st(m23), e3) : J.Stepped<c, w2, m2, T0, E.Job.done{E.Weak.keep(_, t, t), t}>; J.stepped_later(c, w2, m2, w2, m23, T0, E.Job.done{E.Weak.keep(St.st(m23), t, t), t}, la3, {\{Es.Kept: m22 => e2 => ok2 => el2 => em2 => eo2 => ed2 => (+la2 = Es.same_later(w2, m23, m22, el2, em2, eo2, ed2); %Equal.sym(S.St, E.Weak.keep(St.st(m23), t, t), St.st(m22), e2) : J.Stepped<c, w2, m23, T0, E.Job.done{_, t}>; J.Stepped{w2, m22, ok2, la2, J.Jobs.done{t, T, {==}, pt, p, Sl.may_later(w2, m23, w2, m22, J.Runs(c, T0, T), la2, Sl.may_later(w2, m2, w2, m23, J.Runs(c, T0, T), la3, q))}}); \{}} : @k2: Es.Kept<c, w2, m23, E.Weak.keep(St.st(m23), t, t)> -> J.Stepped<c, w2, m23, T0, E.Job.done{E.Weak.keep(St.st(m23), t, t), t}>}(Es.weak_keep(c, w2, m23, ok3, hc, t, t, T, T, pt, pt, p, St.May.yes{Rn.same(St.Ctx.ds(c), T)})))); \{}}; \{}}} : @b2: Bool -> @k3: Es.Kept<c, w2, m2, E.Weak.keep(St.st(m2), t0, t)> -> J.Stepped<c, w2, m2, T0, E.End.own(b2, E.Weak.keep(St.st(m2), t0, t), t)>}(S.Ref.can_step(t), Es.weak_keep(c, w2, m2, ok, hc, t0, t, T0, T, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), pt, p, q)))

# the head h stays on its arguments
def end_here(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>
) -> J.Stepped<c, w, m, T0, E.End.of(E.Spine.close(xs, (St.st(m), h)), t0)>:
  match he:
    case J.Here{p0, ph, th, px, q}:
      end_of(c, w, m, hc, t0, T0, E.Spine.close(xs, (St.st(m), h)), p0,
        J.got(c, w, m, T0, Sp.Calls(XS, H), E.Spine.close(xs, (St.st(m), h)), q, J.closed(c, w, m, hc, (St.st(m), h), H, xs, XS, px, J.gives(c, w, m, ok, hc, h, H, ph, th))))

# the call does not go on
def stuck(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  +t: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, py: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, ys)>:
  {\{True: he2 => _ => end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he2); \{False: \{J.Here: p0 => _ => _ => _ => q => \{J.Walk: pt => pl => cv => q2 => (+Z = Ev.Term.subst(T, ES, 0n); end_of(c, w, m, hc, t0, T0, E.Spine.close(ys, E.Inst.of(St.st(m), t, l)), p0, J.got(c, w, m, T0, Sp.Calls(YS, Z), E.Spine.close(ys, E.Inst.of(St.st(m), t, l)), J.may_run(c, m, T0, Sp.Calls(XS, H), Sp.Calls(YS, Z), q, q2), J.closed(c, w, m, hc, E.Inst.of(St.st(m), t, l), Z, ys, YS, py, Su.inst(c, w, m, ok, hc, t, l, T, ES, pt, pl, cv))))); \{}}; \{}}; \{}}} : @b2: Bool -> @he3: J.Here<c, w, m, T0, t0, h, xs, H, XS> -> @wa2: J.Walk<c, w, m, H, XS, t, l, T, ES, YS> -> J.Stepped<c, w, m, T0, E.Stuck.if(b2, St.st(m), t0, h, xs, t, l, ys)>}(S.Ref.is(h, S.K.REF()), he, wa)

# A weak head is asked
# --------------------

def want_known(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, +T: Bk.Term, +pt: St.Is(c, w, t, T), tt: Sl.Tight(T), +x: U32, b: Bool, eb: {U32.is_zero(x) == b : Bool}, k: Es.Known<c, w, m, T, x>
) -> J.Stepped<c, w, m, T, E.Want.known(b, St.st(m), t, x)>:
  match b k:
    case True{} _:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.at{t, t, E.Args.nil{}, T, Nil{}, {==}, J.Here{pt, pt, tt, Sp.Args.nil{{==}, {==}}, St.May.yes{Rn.same(St.Ctx.ds(c), T)}}}}
    case False{} Es.Known.none{e}:
      Kt.ft(J.Stepped<c, w, m, T, E.Job.done{St.st(m), x}>, (%e : {U32.is_zero(_) == b : Bool}; eb))
    case False{} Es.Known.some{X, pr, tr, q}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.done{x, X, {==}, pr, tr, q}}

def want(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +T: Bk.Term, +pt: St.Is(c, w, t, T), +tt: Sl.Tight(T)) -> J.Stepped<c, w, m, T, E.Want.of(St.st(m), t)>:
  By.bool(S.Ref.can_step(t), b => J.Stepped<c, w, m, T, E.Want.if(b, St.st(m), t)>, {\{Es.WeakGot: +x => e => k => (%Equal.sym(S.St & U32, E.Weak.get(St.st(m), t), (St.st(m), x), e) : J.Stepped<c, w, m, T, E.Want.got(_, t)>; want_known(c, w, m, ok, t, T, pt, tt, x, U32.is_zero(x), {==}, k)); \{}} : @g2: Es.WeakGot<c, w, m, T, E.Weak.get(St.st(m), t)> -> J.Stepped<c, w, m, T, E.Want.got(E.Weak.get(St.st(m), t), t)>}(Es.weak_get(c, w, m, ok, t, T, pt)), J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.done{t, T, {==}, pt, tt, St.May.yes{Rn.same(St.Ctx.ds(c), T)}}})

# Parts that need no index
# ------------------------

def tight_l(+a: Nat, +b: Nat, h: {Mg.Most(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  Kt.le.zero(a, Rn.most_l(a, b, 0n, (%Equal.sym(Nat, Mg.Most(a, b), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))

def tight_r(+a: Nat, +b: Nat, h: {Mg.Most(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  Kt.le.zero(b, Rn.most_r(a, b, 0n, (%Equal.sym(Nat, Mg.Most(a, b), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))

# A def unfolds
# -------------

# the def H and its body V, whose number is body; or no body
type Bodied<-c: St.Ctx, -w: Mg.Rows, -H: Bk.Term, -body: U32, -fw: U32> is Data:
  Bodied.none{e: {body == 0 : U32}}
  Bodied.some{
    k: Mg.Name, n: Mg.Name, T: Bk.Term, V: Bk.Term, o: Bool, eH: {H == Bk.Term.Ref{k} : Bk.Term},
    g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{n, T, V, o}} : Maybe<Bk.Def>},
    pb: St.Is(c, w, body, V), tb: Sl.Tight(V), ru: St.RuleOk<St.Ctx.N(c), St.Ctx.ds(c), k, V, fw>}

# the walk of the tree of a head at its start: the body of a def on the arguments
def Start(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -T: Bk.Term) -> Data:
  J.Walk<c, w, m, H, XS, t, Nil{}, T, Nil{}, XS>

def covers_tight(-T: Bk.Term, h: Sl.Tight(T)) -> Su.Covers(T, Nil{}):
  %Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}
  {==}

def start_body(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +XS: List<&2, Sp.Call>, +t: U32, +k: Mg.Name, +n: Mg.Name, +T: Bk.Term, +V: Bk.Term, +o: Bool,
  g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{n, T, V, o}} : Maybe<Bk.Def>}, pb: St.Is(c, w, t, V), +tb: Sl.Tight(V)
) -> Start(c, w, m, Bk.Term.Ref{k}, XS, t, V):
  J.Walk{pb, Unit{}, covers_tight(V, tb), St.May.yes{
    %Equal.sym(Bk.Term, Ev.Term.subst(V, Nil{}, 0n), V, Rn.tight_subst(V, Nil{}, tb)) : J.Runs(c, Sp.Calls(XS, Bk.Term.Ref{k}), Sp.Calls(XS, _))
    J.run_calls(St.Ctx.ds(c), XS, Bk.Term.Ref{k}, V, Rn.delta(St.Ctx.ds(c), k, n, T, V, o, g, Rn.tight_closed(V, tb)))}}

def here_args(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> Sp.Args.Is(c, w, xs, XS):
  match he:
    case J.Here{_, _, _, px, _}:
      px

def unfold_if(
  -c: St.Ctx, -w: Mg.Rows, some: Bool, fast: Bool, +body: U32, +fw: U32, es: {Bool.not(U32.is_zero(body)) == some : Bool}, ez: {Bool.not(U32.is_zero(fw)) == fast : Bool}, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  b: Bodied<c, w, H, body, fw>
) -> J.Stepped<c, w, m, T0, E.Unfold.if(some, fast, St.st(m), t0, h, xs, body, fw)>:
  match some fast b:
    case False{} _ _:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case True{} _ Bodied.none{e}:
      Kt.ft(J.Stepped<c, w, m, T0, E.Unfold.if(some, fast, St.st(m), t0, h, xs, body, fw)>, Equal.sym(Bool, False{}, some, (%e : {Bool.not(U32.is_zero(_)) == some : Bool}; es)))
    case True{} True{} Bodied.some{k, n, T, V, o, eH, g, pb, tb, ru}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.fast{t0, h, xs, U32.to_nat(fw), body, H, XS, {==}, he, J.Fast{k, n, T, V, o, fw, eH, g, pb, tb, {==}, Kt.not.t(U32.is_zero(fw), ez), ru}}}
    case True{} False{} Bodied.some{+k, +n, +T, +V, +o, eH, g, pb, tb, _}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, body, Nil{}, xs, H, XS, V, Nil{}, XS, {==}, he,
        (%Equal.sym(Bk.Term, H, Bk.Term.Ref{k}, eH) : Start(c, w, m, _, XS, body, V); start_body(c, w, m, XS, body, k, n, T, V, o, g, pb, tb)), here_args(c, w, m, T0, t0, h, xs, H, XS, he)}}

# what the table of defs has for the def k
type Or0<-x: U32, -b: U32> is Data:
  Or0.none{e: {x == 0 : U32}}
  Or0.same{e: {x == b : U32}}

def def_bodied(-c: St.Ctx, -w: Mg.Rows, -k: U32, +n: Mg.Name, +en: {n == Mg.Names.get(St.Ctx.N(c), k) : Mg.Name}, +o: Bool, -x: S.Def, cu: {Mg.Names.cut(St.Ctx.N(c), k) == False{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool}, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>) -> Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, x), Es.Rule(x)>:
  match d:
    case St.DefOk.none{ex}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, ex) : Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, _), Es.Rule(_)>
      Bodied.none{By.bool(o, o4 => {Es.Part(True{}, o4, S.Def{0, 0, 0, 0}) == 0 : U32}, {==}, {==})}
    case St.DefOk.out{kc, _, _}:
      St.cut_open(Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, x), Es.Rule(x)>, Mg.Names.cut(St.Ctx.N(c), k), kc, cu)
    case St.DefOk.shut{sh, +i, +t, +b, +f, ex, _, T, _, _, _, _, _, _, _, _, _, _, op}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, ex) : Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, _), Es.Rule(_)>
      Bodied.none{Es.part_shut(St.Ctx.N(c), o, i, t, b, f, sh, so, op)}
    case St.DefOk.some{+i, +t, +b, +f, ex, _, +T, +V, +o2, _, _, _, _, gb, _, _, pb, _, cv, _, _, _, ru}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, ex) : Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, _), Es.Rule(_)>
      {\{Or0.none: e => Bodied.none{e}; \{Or0.same: e => (%Equal.sym(U32, Es.Part(True{}, o, S.Def{i, t, b, f}), b, e) : Bodied<c, w, Bk.Term.Ref{n}, _, U32.shr(f)>; Bodied.some{n, n, T, V, o2, {==}, (%Equal.sym(Mg.Name, n, Mg.Names.get(St.Ctx.N(c), k), en) : {Ev.Book.get(St.Ctx.ds(c), _) == Some{Bk.Def{_, T, V, o2}} : Maybe<Bk.Def>}; gb), pb, Kt.eq.nat(Mg.Term.loose(V), 0n, Kt.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), cv)), (%Equal.sym(Mg.Name, n, Mg.Names.get(St.Ctx.N(c), k), en) : St.RuleOk<St.Ctx.N(c), St.Ctx.ds(c), _, V, U32.shr(f)>; ru)}); \{}}} : @o5: Or0<Es.Part(True{}, o, S.Def{i, t, b, f}), b> -> Bodied<c, w, Bk.Term.Ref{n}, Es.Part(True{}, o, S.Def{i, t, b, f}), U32.shr(f)>}(By.bool(o, o3 => Or0<Es.Part(True{}, o3, S.Def{i, t, b, f}), b>, Or0.same{{==}}, By.bool(U32.is_eq(U32.and(f, 1), 1), p => Or0<Bool.pick(U32, p, 0, b), b>, Or0.none{{==}}, Or0.same{{==}})))

# The kinds of heads
# ------------------

# the head comes to G, the number g
def moved(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t0: U32, +g: U32, +xs: E.Args, -T0: Bk.Term, -h: U32, +H: Bk.Term, +G: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  pg: St.Is(c, w, g, G), tg: Sl.Tight(G), r: J.Runs(c, H, G)
) -> J.Stepped<c, w, m, T0, E.Job.at{St.st(m), t0, g, xs}>:
  match he:
    case J.Here{p0, _, _, px, q}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.at{t0, g, xs, G, XS, {==},
        J.Here{p0, pg, tg, px, J.may_run(c, m, T0, Sp.Calls(XS, H), Sp.Calls(XS, G), q, St.May.yes{J.run_calls(St.Ctx.ds(c), XS, H, G, r)})}}}

# the same with a term that was just made
def moved_ran(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +t0: U32, +xs: E.Args, -T0: Bk.Term, -h: U32, +H: Bk.Term, +Z: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  -r: S.St & U32, s: J.Gives(c, w, m, Z, r), g: St.May<m, J.Runs(c, H, Z)>
) -> J.Stepped<c, w, m, T0, E.At.let.of(r, t0, xs)>:
  match he s:
    case J.Here{p0, _, _, px, q} St.Ran{w2, +m2, +t, +T, e, ok, +la, pt, _, p, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Stepped<c, w, m, T0, E.At.let.of(_, t0, xs)>
      J.Stepped{w2, m2, ok, la, J.Jobs.at{t0, t, xs, T, XS, {==},
        J.Here{Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), pt, p, Sp.args_later(c, w, m, w2, m2, la, True{}, xs, XS, px),
          J.may_run(c, m2, T0, Sp.Calls(XS, H), Sp.Calls(XS, T), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(XS, H)), la, q),
            J.may_calls(c, m2, XS, H, T, J.may_both(m2, J.Runs(c, H, Z), {T == Z : Bk.Term}, J.Runs(c, H, T), Sl.may_later(w, m, w2, m2, J.Runs(c, H, Z), la, g), qt,
              a => b => (%Equal.sym(Bk.Term, T, Z, b) : J.Runs(c, H, _); a))))}}}

def no_args(-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -XS: List<&2, Sp.Call>, p: Sp.Args.Is(c, w, xs, XS), h: {E.Args.are_none(xs) == True{} : Bool}) -> {XS == Nil{} : List<&2, Sp.Call>}:
  match p:
    case Sp.Args.nil{_, eq}:
      eq
    case Sp.Args.arg{_, _, _, X, _, e, _, _, _, _, _}:
      Kt.ft({XS == Nil{} : List<&2, Sp.Call>}, Equal.sym(Bool, False{}, True{}, (%e : {E.Args.are_none(_) == True{} : Bool}; h)))

def at_tree(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  eb: {E.Args.are_none(xs) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.At.tree(b, St.st(m), t0, h, xs)>:
  match b he:
    case True{} J.Here{p0, ph, th, px, q}:
      end_of(c, w, m, hc, t0, T0, (St.st(m), h), p0,
        J.got(c, w, m, T0, H, (St.st(m), h), (%no_args(c, w, xs, XS, px, eb) : St.May<m, J.Runs(c, T0, Sp.Calls(_, H))>; q), J.gives(c, w, m, ok, hc, h, H, ph, th)))
    case False{} J.Here{+p0, +ph, +th, +px, +q}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, h, Nil{}, xs, H, XS, H, Nil{}, XS, {==}, he,
        J.Walk{ph, Unit{}, covers_tight(H, th), St.May.yes{(%Equal.sym(Bk.Term, Ev.Term.subst(H, Nil{}, 0n), H, Rn.tight_subst(H, Nil{}, th)) : J.Runs(c, Sp.Calls(XS, H), Sp.Calls(XS, _)); Rn.same(St.Ctx.ds(c), Sp.Calls(XS, H)))}}, px}}

def here_tight(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> Sl.Tight(H):
  match he:
    case J.Here{_, _, th, _, _}:
      th

def name_of(H: Bk.Term) -> Mg.Name:
  match H:
    case Bk.Term.Ref{k}:
      k
    case _:
      Nil{}

def at_ref(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  lk: {Mg.Leaf.ok(St.Ctx.N(c), 3n, h) == True{} : Bool}, +eH: {H == Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(h))} : Bk.Term}, cu: {Mg.Names.cut(St.Ctx.N(c), S.Ref.at(h)) == False{} : Bool}
) -> J.Stepped<c, w, m, T0, E.Unfold.of(E.Def.body(St.st(m), S.Ref.at(h)), t0, h, xs)>:
  +n = name_of(H)
  +en: {n == Mg.Names.get(St.Ctx.N(c), S.Ref.at(h)) : Mg.Name} = Equal.cong(Bk.Term, Mg.Name, x => name_of(x), H, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(h))}, eH)
  %Es.ask_body(St.st(m), S.Ref.at(h)) : J.Stepped<c, w, m, T0, E.Unfold.of(_, t0, h, xs)>
  {\{Es.Viewed: +x2 => d => +m2 => +o => e => so => +ok2 => +la => (+body = Es.Part(True{}, o, x2); +fw = Es.Rule(x2); %Equal.sym(E.Got, Es.Def.ask(St.st(m), S.Ref.at(h), 1, True{}), E.Got{St.st(m2), body, fw}, e) : J.Stepped<c, w, m, T0, E.Unfold.of(_, t0, h, xs)>; J.stepped_later(c, w, m, w, m2, T0, E.Unfold.of(E.Got{St.st(m2), body, fw}, t0, h, xs), la, unfold_if(c, w, Bool.not(U32.is_zero(body)), Bool.not(U32.is_zero(fw)), body, fw, {==}, {==}, m2, ok2, hc, T0, t0, h, xs, Bk.Term.Ref{n}, XS, J.here_later(c, w, m, w, m2, T0, t0, h, xs, Bk.Term.Ref{n}, XS, la, (%Equal.trans(Bk.Term, H, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(h))}, Bk.Term.Ref{n}, eH, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Ref{x}, Mg.Names.get(St.Ctx.N(c), S.Ref.at(h)), n, Equal.sym(Mg.Name, n, Mg.Names.get(St.Ctx.N(c), S.Ref.at(h)), en))) : J.Here<c, w, m, T0, t0, h, xs, _, XS>; he)), def_bodied(c, w, S.Ref.at(h), n, en, o, x2, cu, so, d)))); \{}} : @v2: Es.Viewed<c, w, m, S.Ref.at(h), True{}, Es.Def.ask(St.st(m), S.Ref.at(h), 1, True{})> -> J.Stepped<c, w, m, T0, E.Unfold.of(Es.Def.ask(St.st(m), S.Ref.at(h), 1, True{}), t0, h, xs)>}(Es.viewed(c, w, m, ok, S.Ref.at(h), 1, True{}, Kt.and.r(S.Ref.is_closed(h), Mg.Names.has(St.Ctx.N(c), S.Ref.at(h)), Kt.and.r(Bool.not(Mg.Ref.is_new(h)), Bool.and(S.Ref.is_closed(h), Mg.Names.has(St.Ctx.N(c), S.Ref.at(h))), lk))))

def at_kind(
  -c: St.Ctx, -w: Mg.Rows, k: Nat, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>,
  v: Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(k), k, H)
) -> J.Stepped<c, w, m, T0, E.At.kind(KW.At.old(k), St.st(m), t0, h, xs)>:
  match k:
    case 0n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 1n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 2n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 3n:
      Mg.View0{lk, eq, cu0} = v
      at_ref(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, lk, eq, cu0)
    case 4n:
      Mg.View1b{+mm, +a, +b, +cc, +A, r, pa, o1, +eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : J.Stepped<c, w, m, T0, E.At.flt(_, t0, xs)>
      moved(c, w, m, ok, t0, b, xs, T0, h, H, A, XS, he, pa, (%eq : Sl.Tight(_); here_tight(c, w, m, T0, t0, h, xs, H, XS, he)), J.run_eq(St.Ctx.ds(c), H, A, eq))
    case 5n:
      Mg.View2{+mm, +a, +b, +cc, +A, +B, r, pa, pb, o1, +eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : J.Stepped<c, w, m, T0, E.At.ann(_, t0, xs)>
      moved(c, w, m, ok, t0, a, xs, T0, h, H, A, XS, he, pa, tight_l(Mg.Term.loose(A), Mg.Term.loose(B), (%eq : Sl.Tight(_); here_tight(c, w, m, T0, t0, h, xs, H, XS, he))), (%Equal.sym(Bk.Term, H, Bk.Term.Ann{A, B}, eq) : J.Runs(c, _, A); Rn.unann(St.Ctx.ds(c), A, B)))
    case 6n:
      Mg.View2{+mm, +a, +b, +cc, +A, +B, r, pa, pb, o1, +eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : J.Stepped<c, w, m, T0, E.At.let(_, t0, xs)>
      +tt: Sl.Tight(Bk.Term.Let{Mg.Quan.of(mm), A, B}) = (%eq : Sl.Tight(_); here_tight(c, w, m, T0, t0, h, xs, H, XS, he))
      moved_ran(c, w, m, t0, xs, T0, h, H, Ev.Term.inst(B, A), XS, he, E.Inst.of(St.st(m), b, [a]),
        Su.inst(c, w, m, ok, hc, b, [a], B, Con{A, Nil{}}, pb, Su.Both{Su.Both{pa, tight_l(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), tt)}, Unit{}}, Rn.less_up(Mg.Term.loose(B), 0n, (%Equal.sym(Nat, Nat.sub(Mg.Term.loose(B), 1n), 0n, tight_r(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), tt)) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))),
        St.May.yes{(%Equal.sym(Bk.Term, H, Bk.Term.Let{Mg.Quan.of(mm), A, B}, eq) : J.Runs(c, _, Ev.Term.inst(B, A)); Rn.unlet(St.Ctx.ds(c), Mg.Quan.of(mm), A, B))})
    case 7n:
      Mg.View3{+mm, +a, +b, +cc, +A, +B, +D, r, pa, pb, pd, +eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : J.Stepped<c, w, m, T0, E.At.rwt(_, t0, h, xs)>
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.rwt{t0, h, xs, a, b, cc, A, B, D, XS, {==}, (%eq : J.Here<c, w, m, T0, t0, h, xs, _, XS>; he), pa, pb, pd}}
    case 8n:
      Mg.View2{+mm, +a, +b, +cc, +A, +B, r, pa, pb, o1, +eq} = v
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : J.Stepped<c, w, m, T0, E.At.min(_, t0, h, xs)>
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.min{t0, h, xs, a, b, A, B, XS, {==}, (%eq : J.Here<c, w, m, T0, t0, h, xs, _, XS>; he), pa, pb}}
    case 9n:
      at_tree(c, w, E.Args.are_none(xs), m, ok, hc, T0, t0, h, xs, H, XS, he, {==})
    case 10n:
      at_tree(c, w, E.Args.are_none(xs), m, ok, hc, T0, t0, h, xs, H, XS, he, {==})
    case 11n:
      at_tree(c, w, E.Args.are_none(xs), m, ok, hc, T0, t0, h, xs, H, XS, he, {==})
    case 12n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 13n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 14n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 15n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 16n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 17n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 18n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 19n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 20n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 21n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 22n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 23n:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)
    case 24n+_:
      end_here(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he)

def at_spine(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, -Z: Bk.Term, -r: E.Spine, p0: St.Is(c, w, t0, T0), q: St.May<m, J.Runs(c, T0, Z)>, o: Sp.Opened<c, w, m, True{}, r, Z>
) -> J.Stepped<c, w, m, T0, E.At.spine(r, t0)>:
  match o:
    case Sp.Opened{+h, +xs, +call, +H, +XS, e, _, +ph, th, px, eq}:
      %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, call}, e) : J.Stepped<c, w, m, T0, E.At.spine(_, t0)>
      %Equal.sym(Nat, E.At.way(S.Ref.kind(h)), KW.At.old(U32.to_nat(S.Ref.kind(h))), KW.at_way(h)) : J.Stepped<c, w, m, T0, E.At.kind(_, St.st(m), t0, h, xs)>
      at_kind(c, w, Mg.Knd(h), m, ok, hc, T0, t0, h, xs, H, XS, J.Here{p0, ph, th, px, (%Equal.sym(Bk.Term, Sp.Calls(XS, H), Z, eq) : St.May<m, J.Runs(c, T0, _)>; q)}, Mg.Is.view.at(St.Ctx.N(c), w, h, H, ph))

# no step is left
def over(-c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>, -T0: Bk.Term, e: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> J.Stepped<c, w, m, T0, E.Job.done{St.st(m), S.RFL()}>:
  +m = m
  J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.done{S.RFL(), Bk.Term.Rfl{}, {==}, Sl.is_rfl(c, w), {==}, St.May.dead{e}}}

# E.At.tick, after its step is taken
def Tick(r: S.St & Bool, t0: U32, h: U32, xs: E.Args) -> E.Job:
  (s, over) = r
  E.At.if(over, s, t0, h, xs)

# the machine stands at h
def at_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>
) -> J.Stepped<c, w, m, T0, E.At.tick(St.st(m), t0, h, xs)>:
  %Equal.sym(E.Job, E.At.tick(St.st(m), t0, h, xs), Tick(S.St.tick(St.st(m)), t0, h, xs), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {E.At.tick(St.st(m2), t0, h, xs) == Tick(S.St.tick(St.st(m2)), t0, h, xs) : E.Job}}(m)) : J.Stepped<c, w, m, T0, _>
  {\{Sl.Ticked: +m22 => +b => e => +ok2 => +la => o => (%Equal.sym(S.St & Bool, S.St.tick(St.st(m)), (St.st(m22), b), e) : J.Stepped<c, w, m, T0, Tick(_, t0, h, xs)>; J.stepped_later(c, w, m, w, m22, T0, E.At.if(b, St.st(m22), t0, h, xs), la, {\{True: _ => \{Sl.Over.yes: e2 => over(c, w, m22, ok2, T0, e2); \{Sl.Over.no: e2 => Kt.ft(J.Stepped<c, w, m22, T0, E.Job.done{St.st(m22), S.RFL()}>, e2); \{}}}; \{False: \{J.Here: p0 => ph => th => px => q => _ => at_spine(c, w, m22, ok2, hc, T0, t0, Sp.Calls(XS, H), E.Spine.open(S.Steps.of(h), E.Spine.of(St.st(m22), h, xs)), p0, q, Sp.spine_open(S.Steps.of(h), c, w, m22, ok2, True{}, h, xs, H, XS, ph, th, px)); \{}}; \{}}} : @b2: Bool -> @he2: J.Here<c, w, m22, T0, t0, h, xs, H, XS> -> @o2: Sl.Over<m22, b2> -> J.Stepped<c, w, m22, T0, E.At.if(b2, St.st(m22), t0, h, xs)>}(b, J.here_later(c, w, m, w, m22, T0, t0, h, xs, H, XS, la, he), o))); \{}} : @s2: Sl.Ticked<c, w, m, S.St.tick(St.st(m))> -> J.Stepped<c, w, m, T0, Tick(S.St.tick(St.st(m)), t0, h, xs)>}(Sl.tick(c, w, m, ok))
