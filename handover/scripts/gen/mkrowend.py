# mkrowend.py: writes row_end.bend: the step of a role starts with its row
from talkhead import *
import taut as X
exec(open('mkshut.py').read().split("t=f'''")[0])
SIDE='L.Link.side(l, '+W_+')'
U14=', '.join(['_']*14)
M0=lambda o:f'mid0(f, {o})'
NEWS=lambda q:f'I.{q}(L.Side.news({SIDE}))'
OLD0='Fh.Old{L.News.none(), None{}}'
MU_='Maybe<&2, Ro.Say<L.Body>>'
ROWA=f'I.Row{{{W_}, Rw.order(a), Rw.order(s), Rw.order(c), qf}}'
SN=f'L.Side.with_news({SIDE}, L.News.join(L.News{{a, s, c}}, L.Side.news({SIDE})))'
SR=f'L.Side.with_runs({SIDE}, True{{}})'
M,T,LL=X.A('I.has(more, j)'),X.A('I.has(todo, j)'),X.A('I.has(late, j)')
jt=X.tb(X.so(X.o(X.o(X.F,M),X.o(T,LL)),X.o(T,X.o(M,LL))),[])
t=f'''# A step of a role starts with its row
# ====================================
#
# Written by mkrowend.py. What has no room goes back to the queues. Then the side gives up the cells that nobody needs, and the step runs.

{imp}import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./hears.bend as He
import ./sees.bend as Se
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./evict.bend as Ec
import ./keep.bend as Kp
import ./to_run.bend as Tr2
import ./fresh.bend as Fh
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Ca
import ./row_line.bend as Rl

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# Without a row
# -------------

def mid0(+f: R.Fix, +over: Bool) -> St.Mid:
  St.Mid{{{D}, {G}, Re.Held{{R.Fix.h(f), Nil{{}}}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, R.turn(over, {W_}), I.Due{{None{{}}, None{{}}}}}}

def Holds(+f: R.Fix, +l: L.Link, +over: Bool) -> Data:
  K.P2(St.Fine(l, {M0('over')}, Nil{{}}, 0n, 0n), K.P2(Ta.Others({D}, R.Fix.l0(f), l, {W_}), K.P2(Bl.Blocks(l, R.mean(f)), R.Quiet(R.Fix.l0(f), l, {W_}))))

def holds.of(+f: R.Fix, +l: L.Link, +m: L.Link, +over: Bool, k: Holds(f, l, over), +o2: Bool, fm: St.Fine(m, {M0('o2')}, Nil{{}}, 0n, 0n), o: Ta.Others({D}, l, m, {W_}), +b: Rn.Fewer(l, m), q: R.Quiet(l, m, {W_})) -> Holds(f, m, o2):
  match k:
    case Tuple{{_, Tuple{{o0, Tuple{{+b0, q0}}}}}}:
      Tuple{{fm, Tuple{{Ts.others.then({D}, R.Fix.l0(f), l, m, {W_}, o0, o), Tuple{{Bl.fewer(l, m, R.mean(f), b, b0), R.quiet.then(R.Fix.l0(f), l, m, {W_}, q0, q)}}}}}}

def holds.fine(+f: R.Fix, +l: L.Link, +over: Bool, k: Holds(f, l, over)) -> St.Fine(l, {M0('over')}, Nil{{}}, 0n, 0n):
  match k:
    case Tuple{{a, _}}:
      a

# A change of the side w that no table sees
# -----------------------------------------

def fits.same(-s: L.Side, -s0: L.Side, ek: {{Re.kept(s) == Re.kept(s0) : Re.Kept}}, h: W.Fits.side(s), e1: {{L.Side.work(s) == L.Side.work(s0) : L.Marks()}}) -> Unit:
  Unit{{}}

def rest.side(+l: L.Link, +w: L.Who, +s: L.Side, +h: Re.Held, -p: Nat, -o: Nat, +ek: {{Re.kept(s) == Re.kept(L.Link.side(l, w)) : Re.Kept}}, fs: W.Fits.side(L.Link.side(l, w)) -> W.Fits.side(s), r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.set(l, w, s), h, p, o):
  match r:
    case Tuple{{t, +g}}:
      Rs.rest.keep(l, L.Link.set(l, w, s), h, p, o, Re.set.seen(l, w, s, ek), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, fs(Rs.fitted.at(l, w, g)), g), t)

def shapes.set(+l: L.Link, +w: L.Who, +s: L.Side) -> Rn.Fewer(l, L.Link.set(l, w, s)):
  R.fewer.bones(l, L.Link.set(l, w, s), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(L.Link.set(l, w, s)), L.Link.shapes(l), At.set.shapes(l, w, s)))

type Tk4 is Data:
  Tk4{{u: Ro.Talk}}

def same.know(q: Tk4) -> Data:
  Unit

def same.goal(q: Tk4, +k: U32) -> Data:
  match q:
    case Tk4{{+u}}:
      {{Ta.talk4(u, k) == Ta.talk4(u, k) : Ta.Four}}

def same.each(+q: Tk4, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q:
    case Tk4{{+u}}:
      {{==}}

def talks.side(+l: L.Link, +w: L.Who, +s: L.Side, +d: I.Items(), +u: Ro.Talk, es: {{Ts.seen(s) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}}, h: Ta.Talks(l, d, w, u)) -> Ta.Talks(L.Link.set(l, w, s), d, w, u):
  Ln.talks.same(l, L.Link.set(l, w, s), d, w, u, u, h, Ev.in(~Tk4, ~same.know, ~same.goal, ~same.each, Tk4{{u}}, Unit{{}}), x => x, At.set.calls(l, w, s),
    Equal.trans(Ts.Seen, Ts.seen(L.Link.side(L.Link.set(l, w, s), w)), Ts.seen(s), Ts.seen(L.Link.side(l, w)), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(L.Link.set(l, w, s), w), s, Rw.side.set(l, w, s)), es))

'''
for nm,ex,pp in (('news','L.Side.with_news(s, n)','-n: L.News'),('runs','L.Side.with_runs(s, True{})','')):
    c=', ' if pp else ''
    for q,ty,fn in (('kept','Re.Kept','Re.kept'),('seen','Ts.Seen','Ts.seen'),('wait','L.Wait','L.Side.wait')):
        t+=f'''def {nm}.{q}(s: L.Side{c}{pp}) -> {{{fn}({ex}) == {fn}(s) : {ty}}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

'''
    t+=f'''def {nm}.fits(s: L.Side{c}{pp}, h: W.Fits.side(s)) -> W.Fits.side({ex}):
  match s:
    case L.Side{{{U14}}}:
      h

'''
t+=f'''def news.idle(s: L.Side, -n: L.News) -> {{L.Side.is_idle(L.Side.with_news(s, n)) == L.Side.is_idle(s) : Bool}}:
  match s:
''' + ''.join(f"    case L.Side{{{', '.join(['_']*12)}, {a}}}:\n      {{==}}\n" for a in ('False{}, False{}','False{}, True{}','True{}, _')) + f'''
def news.user(s: L.Side, -n: L.News) -> {{L.Side.user(L.Side.with_news(s, n)) == L.Side.user(s) : {MU_}}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

# What stays in the queues
# ------------------------

def join.has(q: L.Queue, new: L.Queue, +j: U32, h: {{todo(new) == Nil{{}} : L.Us()}}) -> So(Tt.so(I.in_queue(new, j) || I.has(Rw.order(q), j), I.in_queue(L.Queue.join(q, new), j))):
  match q new:
    case L.Queue{{+todo, +late}} L.Queue{{+t2, +more}}:
      %Equal.sym(L.Us(), t2, Nil{{}}, h) : So(Tt.so((I.has(_, j) || I.has(more, j)) || I.has(Rw.order(L.Queue{{todo, late}}), j), I.has(todo, j) || I.has(List.append(&2, U32, more, late), j)))
      %Equal.sym(Bool, I.has(Rw.order(L.Queue{{todo, late}}), j), I.has(todo, j) || I.has(late, j), Rw.order.has(L.Queue{{todo, late}}, j)) : So(Tt.so((False{{}} || I.has(more, j)) || _, I.has(todo, j) || I.has(List.append(&2, U32, more, late), j)))
      %Equal.sym(Bool, I.has(List.append(&2, U32, more, late), j), I.has(more, j) || I.has(late, j), At.in.append(more, late, j)) : So(Tt.so((False{{}} || I.has(more, j)) || (I.has(todo, j) || I.has(late, j)), I.has(todo, j) || _))
      {jt}

def todo(q: L.Queue) -> L.Us():
  match q:
    case L.Queue{{t, _}}:
      t

'''
i=t.index('def join.has('); j=t.index('def todo('); t=t[:i]+t[j:]+t[i:j]
qs=('answers','submits','cancels'); LT=dict(zip(qs,'asc'))
for k in range(3):
    n=qs[k]
    t+=f'''def Old.{n}(o: Fh.Old) -> L.Us():
  match o:
    case Fh.Old{{L.News{{{', '.join('x' if z==k else '_' for z in range(3))}}}, _}}:
      todo(x)

def old.{n}(s: L.Side) -> {{Old.{n}(Fh.old(s)) == todo(I.{n}(L.Side.news(s))) : L.Us()}}:
  match s:
    case L.Side{{{', '.join(['_']*11)}, L.News{{{', '.join('L.Queue{_, _}' if z==k else '_' for z in range(3))}}}, _, _}}:
      {{==}}

def join.{n}(+a: L.Queue, +s: L.Queue, +c: L.Queue, new: L.News) -> {{I.{n}(L.News.join(L.News{{a, s, c}}, new)) == L.Queue.join({LT[n]}, I.{n}(new)) : L.Queue}}:
  match new:
    case L.News{{_, _, _}}:
      {{==}}

def left.{n}.goal(q: Lf, +j: U32) -> Data:
  match q:
    case Lf{{+l, +w, +a, +s, +c, _}}:
      {{Tt.so(I.s.{n}(l, w, j) || I.has(Rw.order({LT[n]}), j), I.in_queue(I.{n}(L.News.join(L.News{{a, s, c}}, L.Side.news(L.Link.side(l, w)))), j)) == True{{}} : Bool}}

def left.{n}(+q: Lf, +h: left.know(q), +j: U32) -> left.{n}.goal(q, j):
  match q h:
    case Lf{{+l, +w, +a, +s, +c, _}} Tuple{{+e, _}}:
      %Equal.sym(L.Queue, I.{n}(L.News.join(L.News{{a, s, c}}, L.Side.news(L.Link.side(l, w)))), L.Queue.join({LT[n]}, I.{n}(L.Side.news(L.Link.side(l, w)))), join.{n}(a, s, c, L.Side.news(L.Link.side(l, w)))) : {{Tt.so(I.s.{n}(l, w, j) || I.has(Rw.order({LT[n]}), j), I.in_queue(_, j)) == True{{}} : Bool}}
      join.has({LT[n]}, I.{n}(L.Side.news(L.Link.side(l, w))), j, (%old.{n}(L.Link.side(l, w)) : {{_ == Nil{{}} : L.Us()}}; Equal.cong(Fh.Old, L.Us(), z => Old.{n}(z), Fh.old(L.Link.side(l, w)), {OLD0}, e)))

'''
t=t.replace("def left.answers.goal(",f'''type Lf is Data:
  Lf{{l: L.Link, w: L.Who, a: L.Queue, s: L.Queue, c: L.Queue, qf: L.Us()}}

def left.know(q: Lf) -> Data:
  match q:
    case Lf{{+l, +w, _, _, _, _}}:
      K.P2({{Fh.old(L.Link.side(l, w)) == {OLD0} : Fh.Old}}, Unit)

def left.answers.goal(''',1)
t+=f'''type Fr2 is Data:
  Fr2{{qf: L.Us(), over: Bool, w: L.Who}}

# the answers that w waits for stay only when the wait is over
def Over(qf: L.Us(), -over: Bool) -> Data:
  match qf:
    case Nil{{}}:
      Unit
    case Con{{_, _}}:
      {{over == True{{}} : Bool}}

def first.know(q: Fr2) -> Data:
  match q:
    case Fr2{{+qf, over, _}}:
      Over(qf, over)

def first.goal(q: Fr2, +j: U32) -> Data:
  match q:
    case Fr2{{+qf, +over, +w}}:
      So(Tt.so(I.has(qf, j), I.is_who(R.turn(over, w), w)))

def over.who(over: Bool, +w: L.Who, h: {{over == True{{}} : Bool}}) -> So(I.is_who(R.turn(over, w), w)):
  match over:
    case True{{}}:
      At.who.refl(w)
    case False{{}}:
      h

def first.of(qf: L.Us(), +over: Bool, +w: L.Who, +j: U32, h: Over(qf, over)) -> So(Tt.so(I.has(qf, j), I.is_who(R.turn(over, w), w))):
  match qf h:
    case Nil{{}} _:
      {{==}}
    case Con{{+x, +r}} e:
      Rl.so.always(U32.is_eq(x, j) || I.has(r, j), I.is_who(R.turn(over, w), w), over.who(over, w, e))

def first.each(+q: Fr2, +h: first.know(q), +j: U32) -> first.goal(q, j):
  match q:
    case Fr2{{+qf, +over, +w}}:
      first.of(qf, over, w, j, h)

# LAW: after the row its rest is in the queues again
def Ok0.at(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +u: Ro.Talk, +cs: Ln.Claims()) -> Type:
  {{Ln.heard(f, rev) == Some{{Ro.Heard{{u, cs}}}} : {HE}}} & Ro.Claims.hold(R.Fix.r(f), cs) & Tk.Tokens(R.Fix.r(f), l, {D}) & K.P2(Holds(f, l, over), K.P2(Ta.Talks(l, {D}, {W_}, u), K.P2(Ln.Ready(f, l, u, over, rev), K.P2(R.Awake(l, {W_}), {{L.Side.user({SIDE}) == None{{}} : {MU_}}}))))

def Ok0(+f: R.Fix, x: L.Line) -> Type:
  match x:
    case L.Line{{+l, +rev, _, +over}}:
      Sigma<Ro.Talk, u => Sigma<Ln.Claims(), cs => Ok0.at(f, l, over, rev, u, cs)>>

def ready.news(over: Bool, +f: R.Fix, +l: L.Link, +n: L.News, +u: Ro.Talk, +rev: List<&2, L.Put>, h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n)), u, over, rev):
  +m = {{L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n)) : L.Link}}
  READY

def side.old(s: L.Side) -> {{Old.user(Fh.old(s)) == L.Side.user(s) : {MU_}}}:
  match s:
    case L.Side{{{', '.join(['_']*11)}, L.News{{_, _, _}}, _, _}}:
      {{==}}

def Old.user(o: Fh.Old) -> {MU_}:
  match o:
    case Fh.Old{{_, u}}:
      u

def keep.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {{Fh.old({SIDE}) == {OLD0} : Fh.Old}}, +ho: Over(qf, over), x1: Ln.Ok(f, L.Line{{l, rev, room, over}}, {ROWA})) -> Ok0(f, L.Line.keep(L.Line{{l, rev, room, over}}, {W_}, L.News{{a, s, c}})):
  match x1:
    case Tuple{{+u, Tuple{{+cs, Tuple{{eh, Tuple{{hold, Tuple{{tok, Tuple{{Tuple{{+fl, Tuple{{o0, Tuple{{b0, Tuple{{q0, +aw}}}}}}}}, Tuple{{ht, hr}}}}}}}}}}}}}}:
      +n1 = {{L.News.join(L.News{{a, s, c}}, L.Side.news({SIDE})) : L.News}}
      +sn = {{L.Side.with_news({SIDE}, n1) : L.Side}}
      +m = {{L.Link.set(l, {W_}, sn) : L.Link}}
      +lf = {{Lf{{l, {W_}, a, s, c, qf}} : Lf}}
      +old = {{Fr.fine.spots(l, R.mid(f, over, {ROWA}), Nil{{}}, 0n, 0n, fl) : St.Spots(l, R.mid(f, over, {ROWA}), Nil{{}})}}
      Tuple{{u, Tuple{{cs, Tuple{{eh, Tuple{{hold, Tuple{{Ln.tokens.calls(R.Fix.r(f), l, m, {D}, At.set.calls(l, {W_}, sn), tok),
        Tuple{{Tuple{{Tuple{{Kp.keep(l, {D}, {G}, {W_}, n1, Rw.order(a), Rw.order(s), Rw.order(c), qf, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, R.turn(over, {W_}), old, Ev.in(~Lf, ~left.know, ~left.answers.goal, ~left.answers, lf, Tuple{{e, Unit{{}}}}), Ev.in(~Lf, ~left.know, ~left.submits.goal, ~left.submits, lf, Tuple{{e, Unit{{}}}}), Ev.in(~Lf, ~left.know, ~left.cancels.goal, ~left.cancels, lf, Tuple{{e, Unit{{}}}}), Ev.in(~Fr2, ~first.know, ~first.goal, ~first.each, Fr2{{qf, over, {W_}}}, ho)),
              rest.side(l, {W_}, sn, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n, news.kept({SIDE}, n1), z => news.fits({SIDE}, n1, z), Fr.fine.rest(l, R.mid(f, over, {ROWA}), Nil{{}}, 0n, 0n, fl))}},
            Tuple{{Ts.others.then({D}, R.Fix.l0(f), l, m, {W_}, o0, Ts.others.set({D}, l, {W_}, sn)), Tuple{{Bl.fewer(l, m, R.mean(f), shapes.set(l, {W_}, sn), b0), R.quiet.then(R.Fix.l0(f), l, m, {W_}, q0, R.quiet.set(l, {W_}, sn))}}}}}},
          Tuple{{talks.side(l, {W_}, sn, {D}, u, news.seen({SIDE}, n1), ht), Tuple{{ready.news(over, f, l, n1, u, rev, hr),
            Tuple{{(%Equal.sym(L.Side, L.Link.side(m, {W_}), sn, Rw.side.set(l, {W_}, sn)) : {{L.Side.is_idle(_) == True{{}} : Bool}}; %Equal.sym(Bool, L.Side.is_idle(sn), L.Side.is_idle({SIDE}), news.idle({SIDE}, n1)) : {{_ == True{{}} : Bool}}; aw),
              (%Equal.sym(L.Side, L.Link.side(m, {W_}), sn, Rw.side.set(l, {W_}, sn)) : {{L.Side.user(_) == None{{}} : {MU_}}}; %Equal.sym({MU_}, L.Side.user(sn), L.Side.user({SIDE}), news.user({SIDE}, n1)) : {{_ == None{{}} : {MU_}}};
                %side.old({SIDE}) : {{_ == None{{}} : {MU_}}}; Equal.cong(Fh.Old, {MU_}, z => Old.user(z), Fh.old({SIDE}), {OLD0}, e))}}}}}}}}}}}}}}}}}}

def keep(+f: R.Fix, x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {{Fh.old(L.Link.side(L.Line.link(x), {W_})) == {OLD0} : Fh.Old}}, +ho: Over(qf, L.Line.is_over(x)), x1: Ln.Ok(f, x, {ROWA})) -> Ok0(f, L.Line.keep(x, {W_}, L.News{{a, s, c}})):
  match x:
    case L.Line{{+l, +rev, +room, +over}}:
      keep.at(f, l, rev, room, over, a, s, c, qf, e, ho, x1)

# The whole row
# -------------

def none(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{{}}:
      True{{}}
    case Con{{_, _}}:
      False{{}}

def no.con(-A: Data, -G: Type, -p: A, -ps: List<&2, A>, e: {{Con{{p, ps}} == Nil{{}} : List<&2, A>}}) -> G:
  K.ff(G, Equal.cong(List<&2, A>, Bool, z => none(A, z), Con{{p, ps}}, Nil{{}}, e))

def full.over(over: Bool, qf: L.Us(), +f: R.Fix, -l: L.Link, rev: List<&2, L.Put>, -room: Nat, -u: Ro.Talk, h: Rl.Full(L.Line{{l, rev, room, over}}, qf), r: Ln.Ready(f, l, u, over, rev)) -> Over(qf, over):
  match over qf rev h r:
    case _ Nil{{}} _ _ _:
      Unit{{}}
    case True{{}} Con{{_, _}} _ _ _:
      {{==}}
    case False{{}} Con{{_, _}} Nil{{}} e _:
      Equal.sym(Bool, True{{}}, False{{}}, e)
    case False{{}} Con{{_, _}} Con{{+p, +ps}} _ Tuple{{e, _}}:
      no.con(L.Put, {{False{{}} == True{{}} : Bool}}, p, ps, e)

def full.ok(+f: R.Fix, x: L.Line, +row: I.Row, +qf: L.Us(), h: Rl.Full(x, qf), x1: Ln.Ok(f, x, row)) -> Ln.Ok(f, x, row) & Over(qf, L.Line.is_over(x)):
  match x x1:
    case {'L.Line{+l, +rev, +room, +over}'} Tuple{{+u, Tuple{{+cs, Tuple{{e, Tuple{{hold, Tuple{{tok, Tuple{{+k, Tuple{{+ht, +hr}}}}}}}}}}}}}}:
      Tuple{{Tuple{{u, Tuple{{cs, Tuple{{e, Tuple{{hold, Tuple{{tok, Tuple{{k, Tuple{{ht, hr}}}}}}}}}}}}}}, full.over(over, qf, f, l, rev, room, u, h, hr)}}

'''
RD=f'''match over h:
    case True{{}} r:
      r
    case False{{}} Tuple{{a, Tuple{{b, d}}}}:
      Tuple{{a, Tuple{{b, (%Equal.sym(L.Side, L.Link.side(L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n)), {W_}), L.Side.with_news({SIDE}, n), Rw.side.set(l, {W_}, L.Side.with_news({SIDE}, n))) : {{I.is.waiting(False{{}}, L.Side.wait(_), W.wait(u), W.open(u), L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n))) == True{{}} : Bool}};
        %Equal.sym(L.Wait, L.Side.wait(L.Side.with_news({SIDE}, n)), L.Side.wait({SIDE}), news.wait({SIDE}, n)) : {{I.is.waiting(False{{}}, _, W.wait(u), W.open(u), L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n))) == True{{}} : Bool}};
        Wt.waiting.calls(False{{}}, L.Side.wait({SIDE}), W.wait(u), W.open(u), l, L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n)), At.set.calls(l, {W_}, L.Side.with_news({SIDE}, n)), d))}}}}'''
t=t.replace(f"  +m = {{L.Link.set(l, {W_}, L.Side.with_news({SIDE}, n)) : L.Link}}\n  READY",'  '+RD)
i=t.index('def side.old('); j=t.index('def Old.user('); k=t.index('\n\n',j)+2; t=t[:i]+t[j:k]+t[i:j]+t[k:]
t=t.replace(t[t.index('def fits.same('):t.index('def rest.side(')],'')
# the chain of the queues
HP='+hw: '+NW+', +hm: Ca.Mains(f)'
OA,OS,OC=('Rw.order(a)','Rw.order(s)','Rw.order(c)')
X0E=f'+x0: L.Line, +e: {{Fh.old(L.Link.side(L.Line.link(x0), {W_})) == {OLD0} : Fh.Old}}'
def young(x): return f"Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link({x}), {W_})), Fh.old(L.Link.side(L.Line.link(x0), {W_})), {OLD0}, Y, e)"
t+=f'''def cancels(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +s: L.Queue, {X0E}, +y: Rl.Young(x0, x, {W_}), h: Rl.Taken.cancel(f, t, x, {OA}, {OS}, Nil{{}})) -> Ok0(f, L.Taken.cancels(t, {W_}, a, s)):
  match t h:
    case L.Taken{{+z, +c}} Tuple{{k, Tuple{{_, +y2}}}}:
      keep(f, z, a, s, c, Nil{{}}, {young('z').replace('Y',f'Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), {W_}, y, y2)')}, Unit{{}}, k)

def answers(+f: R.Fix, t: L.Taken, +x: L.Line, +s: L.Queue, +c: L.Queue, {X0E}, +y: Rl.Young(x0, x, {W_}), {HP}, h: Rl.Taken.answer(f, t, x, {OS}, {OC}, Nil{{}})) -> Ok0(f, L.Taken.answers(t, {W_}, s, c)):
  match t h:
    case L.Taken{{+z, +a}} Tuple{{k, Tuple{{_, +y2}}}}:
      cancels(f, L.Line.queue.if(L.Line.is_over(z), c, z, L.What.cancel{{}}, {W_}), z, a, s, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), {W_}, y, y2), Rl.queue.if.cancel(L.Line.is_over(z), c, f, z, {OA}, {OS}, Nil{{}}, hw, hm, {{==}}, k))

def can.is(x: L.Line, -w: L.Who) -> {{Ra.can(x, w) == L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}}:
  match x:
    case L.Line{{_, _, _, _}}:
      {{==}}

def submits(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +c: L.Queue, {X0E}, +y: Rl.Young(x0, x, {W_}), {HP}, h: Rl.Taken.submit(f, t, x, {OA}, {OC}, Nil{{}})) -> Ok0(f, L.Taken.submits(t, {W_}, a, c)):
  match t h:
    case L.Taken{{+z, +s}} Tuple{{k, Tuple{{_, +y2}}}}:
      +b = {{L.Line.is_over(z) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(z), {W_}))) : Bool}}
      answers(f, L.Line.queue.if(b, a, z, L.What.answer{{}}, {W_}), z, s, c, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), {W_}, y, y2), hw, hm, Rl.queue.if.answer(b, a, f, z, {OS}, {OC}, Nil{{}}, hw, hm, can.is(z, {W_}), k))

def first(+f: R.Fix, g: L.Went, n: L.News, {X0E}, {HP}, h: @+a: L.Queue -> @+s: L.Queue -> @+c: L.Queue -> {{n == L.News{{a, s, c}} : L.News}} -> Rl.Went.first(f, g, x0, Nil{{}}, {OA}, {OS}, {OC})) -> Ok0(f, L.Went.first(g, {W_}, n)):
  match g n:
    case L.Went{{+x, Nil{{}}}} L.News{{+a, +s, +c}}:
      first.nil(f, x, a, s, c, x0, e, hw, hm, h(a)(s)(c)({{==}}))
    case L.Went{{+x, Con{{+k, +r}}}} L.News{{+a, +s, +c}}:
      first.con(f, x, k, r, a, s, c, x0, e, h(a)(s)(c)({{==}}))

'''
i=t.index('def first(+f'); t=t[:i]+f'''def first.nil(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, {X0E}, {HP}, h: Rl.Went.first(f, L.Went{{x, Nil{{}}}}, x0, Nil{{}}, {OA}, {OS}, {OC})) -> Ok0(f, L.Taken.submits(L.Line.queue(s, x, L.What.submit{{}}, {W_}), {W_}, a, c)):
  match h:
    case Tuple{{k, Tuple{{_, Tuple{{_, +y}}}}}}:
      submits(f, L.Line.queue(s, x, L.What.submit{{}}, {W_}), x, a, c, x0, e, y, hw, hm, Rl.queue.submit(s, f, x, {OA}, {OC}, Nil{{}}, hw, hm, k))

def con.keep(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {{Fh.old(L.Link.side(L.Line.link(x), {W_})) == {OLD0} : Fh.Old}}, h: Ln.Ok(f, x, {ROWA}) & Over(qf, L.Line.is_over(x))) -> Ok0(f, L.Line.keep(x, {W_}, L.News{{a, s, c}})):
  match h:
    case Tuple{{k, ho}}:
      keep(f, x, a, s, c, qf, e, ho, k)

def first.con(+f: R.Fix, +x: L.Line, +k0: U32, +r: L.Us(), +a: L.Queue, +s: L.Queue, +c: L.Queue, {X0E}, h: Rl.Went.first(f, L.Went{{x, Con{{k0, r}}}}, x0, Nil{{}}, {OA}, {OS}, {OC})) -> Ok0(f, L.Line.keep(x, {W_}, L.News{{a, s, c}})):
  match h:
    case Tuple{{k, Tuple{{fu, Tuple{{_, +y}}}}}}:
      con.keep(f, x, a, s, c, Con{{k0, List.append(&2, U32, r, Nil{{}})}}, {young('x').replace('Y','y')}, full.ok(f, x, I.Row{{{W_}, {OA}, {OS}, {OC}, Con{{k0, List.append(&2, U32, r, Nil{{}})}}}}, Con{{k0, List.append(&2, U32, r, Nil{{}})}}, fu, k))

'''+t[i:]
t+=f'''def old.unheard(s: L.Side) -> {{Fh.old(L.Side.unheard(s)) == {OLD0} : Fh.Old}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def user.link(m: {MU_}, l: L.Link, +w: L.Who, -c: Nat, -o: Bool) -> {{L.Link.side(L.Line.link(L.Line.user(L.Line{{l, Nil{{}}, c, o}}, m)), w) == L.Link.side(l, w) : L.Side}}:
  match m:
    case Some{{+u}}:
      Rw.side.gone(l, L.Say.body(u), w)
    case None{{}}:
      {{==}}

# LAW: the row of the role w
def line(+f: R.Fix, +l: L.Link, +c0: Nat, +e0: {{R.Fix.l0(f) == l : L.Link}}, +fl: St.Fine(l, Rw.base(f), Nil{{}}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, {W_}), ht: Ta.Talks(l, {D}, {W_}, R.Fix.t(f)), hq: Ln.Waits(l, {W_}, R.Fix.t(f)), +hu: Ln.Speaks(f, L.Side.user({SIDE})), {HP}, tk: Tk.Tokens(R.Fix.r(f), l, {D})) ->
  Ok0(f, L.Link.line({W_}, L.Line{{l, Nil{{}}, c0, L.Wait.is_none(L.Side.wait({SIDE}))}})):
  +x0 = {{L.Line.user(L.Line{{L.Link.set(l, {W_}, L.Side.unheard({SIDE})), Nil{{}}, c0, L.Wait.is_none(L.Side.wait({SIDE}))}}, L.Side.user({SIDE})) : L.Line}}
  +u1 = {{L.Link.set(l, {W_}, L.Side.unheard({SIDE})) : L.Link}}
  +e = {{Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(x0), {W_})), Fh.old(L.Side.unheard({SIDE})), {OLD0}, Equal.cong(L.Side, Fh.Old, z => Fh.old(z), L.Link.side(L.Line.link(x0), {W_}), L.Side.unheard({SIDE}),
    Equal.trans(L.Side, L.Link.side(L.Line.link(x0), {W_}), L.Link.side(u1, {W_}), L.Side.unheard({SIDE}), user.link(L.Side.user({SIDE}), u1, {W_}, c0, L.Wait.is_none(L.Side.wait({SIDE}))), Rw.side.set(l, {W_}, L.Side.unheard({SIDE})))), old.unheard({SIDE})) : {{Fh.old(L.Link.side(L.Line.link(x0), {W_})) == {OLD0} : Fh.Old}}}}
  first(f, L.Line.go(L.Side.first({SIDE}), L.What.answer{{}}, {W_}, x0), L.Side.news({SIDE}), x0, e, hw, hm, +a => +s => +c => en =>
    whole(f, l, x0, a, s, c, en, hw, hm, Ln.start(f, l, c0, e0, fl, hb, ha, ht, hq, hu, tk)))

'''
i=t.index('# LAW: the row of the role w\n'); t=t[:i]+f'''def whole(+f: R.Fix, +l: L.Link, +x0: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +en: {{L.Side.news({SIDE}) == L.News{{a, s, c}} : L.News}}, {HP}, x1: Ln.Ok(f, x0, Rw.row0(l, {W_}))) -> Rl.Went.first(f, L.Line.go(L.Side.first({SIDE}), L.What.answer{{}}, {W_}, x0), x0, Nil{{}}, {OA}, {OS}, {OC}):
  +qf = {{L.Side.first({SIDE}) : L.Us()}}
  Rl.go.first(qf, f, x0, Nil{{}}, {OA}, {OS}, {OC}, hw, hm, (%Equal.sym(L.Us(), List.append(&2, U32, qf, Nil{{}}), qf, K.app.nil(U32, qf)) : Ln.Ok(f, x0, I.Row{{{W_}, {OA}, {OS}, {OC}, _}});
    %en : Ln.Ok(f, x0, I.Row{{{W_}, Rw.order(I.answers(_)), Rw.order(I.submits(_)), Rw.order(I.cancels(_)), qf}}); x1))

'''+t[i:]
t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('as Tr2','as Tr0')
open(B0+'row_end.bend','w').write(t)
