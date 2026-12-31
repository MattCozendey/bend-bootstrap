import re,sys
exec(open('SCRATCH/a2.py',encoding='utf8').read().split('# ---------------------------------------------------------------- laws.bend')[0])
S='WORKTREE/src/'
rs=lambda p:open(S+p,encoding='utf8').read()
def ws(p,t): open(S+p,'w',encoding='utf8',newline='').write(t)
gen=lambda s:s.replace('Tu.Edited','Edited').replace('G.at.no','G.at.no')
# --- shared: what edits say of a home
NE='Targets/Wasm/Link/proofs/num_edit.bend'; e=rs(NE); parts=''
for n in('none.l','none.r','after.quiet','after.here'):
    m=getdef(e,n); d=m[0].rstrip()+'\n\n'; e=e[:m.start()]+e[m.end():]
    d=re.sub(r'^def ([\w.]+)\(',r'def \1(-O: Data, ',d,flags=re.M).replace('Ob.Obj','O').replace('Tu.','').replace('O.home.refl','Or.home.refl')
    d=re.sub(r'(?<![\w.])(none\.[lr]|after\.quiet)\((?!-O)',r'\1(O, ',d); d=re.sub(r'S\.At\(O','S.At(O',d); parts+=d
e=re.sub(r'(?<![\w.])(none\.[lr]|after\.quiet|after\.here)\(',r'Tu.\1(Ob.Obj, ',e); ws(NE,e)
import glob,os
for f in glob.glob(S+'**/*.bend',recursive=True):
    t=open(f,encoding='utf8').read()
    if re.search(r'(?<![\w.])E\.(none\.[lr]|after\.quiet|after\.here)\(',t) and 'num_edit.bend as E' in t:
        t=re.sub(r'(?<![\w.])E\.(none\.[lr]|after\.quiet|after\.here)\(',r'Tu.\1(Ob.Obj, ',t); assert ' as Tu' in t,f; open(f,'w',encoding='utf8',newline='').write(t)
u=rs('Targets/shared/proofs/turns.bend')
said='''# What the edits say of a home
# ---------------------------

'''+parts+'''# x: the object of a home after some edits, m: before them. e: the edit of this home
def Said(-O: Data, -x: Maybe<&2, O>, -m: Maybe<&2, O>, e: Maybe<&2, Be.Edit<O>>) -> Data:
  match e:
    case None{}:
      {x == m : Maybe<&2, O>}
    case Some{Be.Edit{_, _, p}}:
      {x == p : Maybe<&2, O>}

def said.if(-O: Data, b: Bool, +h: Nt.Home, +i: Nt.Home, +o: Maybe<&2, O>, +p: Maybe<&2, O>, +rest: List<&2, Be.Edit<O>>, +m: Maybe<&2, O>, +eb: {Cmp.is_eq(Hm.Home.cmp(h, i)) == b : Bool}, n: {Edited(O, rest, i) == None{} : Maybe<&2, Be.Edit<O>>},
  ih: Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), S.At(O, Hm.Home.cmp(h, i), p, m), Edited(O, rest, h))) -> Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), m, Edited.if(O, b, Be.Edit{i, o, p}, Edited(O, rest, h))):
  match b:
    case True{}:
      +c = {Wo.is_eq.cmp(Hm.Home.cmp(h, i), eb) : {Hm.Home.cmp(h, i) == EQ{} : Cmp}}
      %Equal.sym(Cmp, Hm.Home.cmp(h, i), EQ{}, c) : {G.After(O, rest, h, S.At(O, _, p, m)) == p : Maybe<&2, O>}
      after.quiet(O, rest, h, p, (%Equal.sym(Nt.Home, h, i, Or.home.eq(h, i, c)) : {Edited(O, rest, _) == None{} : Maybe<&2, Be.Edit<O>>}; n))
    case False{}:
      %G.at.no(O, Hm.Home.cmp(h, i), p, m, eb) : Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), _, Edited(O, rest, h))
      ih

# FACT: fair edits leave a home without an edit as it was, and give the others their new object
def said(-O: Data, es: List<&2, Be.Edit<O>>, -g: G.Reg(O), +h: Nt.Home, +m: Maybe<&2, O>, fair: Fair(O, es, g)) -> Said(O, G.After(O, es, h, m), m, Edited(O, es, h)):
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      (_, (_, (n, more))) = fair
      said.if(O, Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, o, p, rest, m, {==}, n, said(O, rest, g, h, S.At(O, Hm.Home.cmp(h, i), p, m), more))

'''
a='# Turns that are right\n# ----'; assert u.count(a)==1; u=u.replace(a,said+a)
for path,al in(('./label_sorted.bend','S'),('./home_order.bend','Or'),('../../../Shared/proofs/word.bend','Wo')): u=imp(u,path,al)
ws('Targets/shared/proofs/turns.bend',u)
# --- turn_new.bend: the hidden functions go to the linker side
t=rd('turn_new.bend'); i=t.index('# Hidden functions\n# ---'); j=t.index('# Homes that are there\n# ---'); HID=t[i:j]; t=t[:i]+t[j:]; imh=t[t.index('import Base'):t.index('\n\n',t.index('import Base'))]; wr('turn_new.bend',t)
# --- turn_of.bend
t=rd('turn_of.bend'); i=t.index('# The turn\n# ---'); 
keep=''.join(getdef(t,n)[0].rstrip()+'\n\n' for n in('quiet.has','had.of','Asks','fresh'))
t=t[:i]+'''# The turn
# --------

def Last(+l: Lk.Linked, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +rt: Ob.Obj, +os: List<&2, Nt.Home>) -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Last{l, hs, k, Ob.Obj.homes(rt, Nil{}), os, Co.Picked.empty()}

# what is known of the turn t after the turns us, when the engine st has the objects of its program and the linker gave l and os
def Good(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +l: Lk.Linked, +os: List<&2, Nt.Home>) -> Data:
  K.P2(Tt.Asked(t, us, Op.Seed.runtime(Ob.Obj, n)), K.P2(Tt.Right(us, Op.Seed.runtime(Ob.Obj, n)), K.P2(Tt.Told(Con{t, us}, Op.Seed.runtime(Ob.Obj, n)),
    K.P2(La.Program(Tn.Turns.homes(Con{t, us}), hs, Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}), Op.Seed.fuel(Ob.Obj, n), ds), La.Stay(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), st)))))

def kept.in(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ps: List<&2, Lk.Patch>, +l: Lk.Linked, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, True{}} == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, q: Good(n, ds, st, t, us, hs, k, l, os)) ->
  La.Kept.in(Con{t, us}, Last(l, hs, k, Tn.Turn.runtime(t), os), After(Ob.Obj, Ob.Obj, Lk.Linked, st, Last(l, hs, k, Tn.Turn.runtime(t), os)), Op.Seed.runtime(Ob.Obj, n)):
  (asked, (right, (told, (prog, st2)))) = q
  (_, (table, _)) = prog
  (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Lk.Linked, o => Tu.Out.linked(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el),
    ((asked, (Equal.sym(Bool, True{}, Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n))), Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Bool, o => Tu.Out.fits(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el)), right)), (told,
      (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, List<&2, Nt.Home>, o => Tu.Out.odd(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el),
        ({==}, (St.good.empty(), (table, stay.after(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), st, Last(l, hs, k, Tn.Turn.runtime(t), os), st2))))))))

def unless.kept(ok: Bool, +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ps: List<&2, Lk.Patch>, +l: Lk.Linked, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, ok} == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, q: Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)) ->
  La.Unless(Bool.not(ok), La.Kept(n, Con{Op.Op.last{False{}, Last(l, hs, k, Tn.Turn.runtime(t), os)}, g}, Con{t, us})):
  match ok:
    case True{}:
      %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(After(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os))), Last(l, hs, k, Tn.Turn.runtime(t), os), after.last(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os))) :
        La.Kept.in(Con{t, us}, _, After(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os)), Op.Seed.runtime(Ob.Obj, n))
      kept.in(n, ds, Op.run(g, n), t, us, hs, k, ps, l, os, el, q)
    case False{}:
      Unit{}

'''+keep+'''# FACT: a compile that takes this step is one turn more
def ends(lo: Be.LinkOut<Lk.Linked, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +t: Tn.Turn(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: En.Engine,
  +el: {lo == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, +eh: {ss == Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}) : List<&2, Nt.Home>}, +e: {st == Op.run(g, n) : En.Engine}, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {Tn.Turn.runtime(t) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), q: @+l: Lk.Linked -> @+os: List<&2, Nt.Home> -> Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)) ->
  La.Ends(Co.Compiled.of(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, lo, hs, k, ss, st), n, h, ds, ts):
  match lo:
    case Be.LinkOut{+ps, +l, +os, +ok}:
      +rt = Op.Seed.runtime(Ob.Obj, n)
      +q0 = {q(l, os) : Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)}
      (+asked, (+right, (+told, (+prog, +stay)))) = q0
      +eg = {fresh(n, ds, Tn.Turns.homes(Con{t, us}), hs, Tn.Turn.runtime(t), er, prog) : {Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(rt, Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}}
      (g, (Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, (t, (us,
        (%Equal.sym(En.Engine, st, Op.run(g, n), e) : La.Turned(ps, En.Engine.with(_, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, t, us);
         %Equal.sym(List<&2, Nt.Home>, ss, Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}), eh) : La.Turned(ps, En.Engine.with(Op.run(g, n), Co.Last{l, hs, k, _, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, _, os, Co.Picked.empty()}, t, us);
         ({==}, (eb, (ea, (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, List<&2, Lk.Patch>, o => Tu.Out.patches(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(t, us, rt), el),
           (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Bool, o => Tu.Out.fits(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(t, us, rt), el), (asked, (right, (told, (er, (eg,
             ((ew, (%eg : La.Had(_, Op.run(g, n)); had.of(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), Op.run(g, n), {==}, stay))), unless.kept(ok, n, ds, g, t, us, hs, k, ps, l, os, el, q0))))))))))))))))
'''
for path,al in(('./told.bend','Tt'),('../../../Targets/shared/proofs/turns.bend','Tu')): t=imp(t,path,al)
wr('turn_of.bend',t)
open('SCRATCH/hid.txt','w',encoding='utf8').write(HID); open('SCRATCH/hid_im.txt','w',encoding='utf8').write(imh)
