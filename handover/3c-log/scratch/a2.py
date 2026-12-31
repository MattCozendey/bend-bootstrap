import re
R='WORKTREE/src/Incremental/Engine/proofs/'
rd=lambda p:open(R+p,encoding='utf8').read()
def wr(p,t): open(R+p,'w',encoding='utf8',newline='').write(t)
def sub(t,a,b,n=1):
    assert t.count(a)==n,(t.count(a),a[:140]); return t.replace(a,b)
def imp(t,path,al):
    if re.search(r'^import \S+ as '+al+r'$',t,re.M): return t
    i=t.rindex('\nimport '); j=t.index('\n',i+1); return t[:j]+f'\nimport {path} as {al}'+t[j:]
def getdef(t,n,k='def'):
    m=re.search(r'(?:^# [^\n]*\n)*^'+k+' '+re.escape(n)+r'(?=[(:\n]).*?(?=\n\n|\Z)\n*',t,re.M|re.S); assert m,n; return m
def cut(t,n,k='def'): m=getdef(t,n,k); return t[:m.start()]+t[m.end():]
RT='Op.Seed.runtime(Ob.Obj, n)'
# ---------------------------------------------------------------- laws.bend
t=rd('laws.bend'); head=t[:t.index('def Bytes() -> Data:')]
i=t.index('# A. One module for a program\n'); j=t.index('# C. The engine\n'); AB=t[i:j]
f=t.index('# F. After any turns\n'); F=t[f:]
pl0=getdef(t,'Plain').start(); pl1=getdef(t,'the_plain_program','law').end(); PL=t[pl0:pl1]
new=t[:i]+t[j:pl0]+t[pl1:f]
new=sub(new,getdef(new,'Kept.in')[0],'''# the engine st, whose last program is la, had these turns since it made one from nothing. rt:
# the runtime that it was opened with
def Kept.in(ts: Tn.Turns(), +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +rt: Ob.Obj) -> Data:
  match ts:
    case Nil{}:
      {En.Last.rank(la) == 0n : Nat}
    case Con{+t, +rest}:
      K.P2({En.Last.linked(la) == Tt.Linked(Con{t, rest}, rt) : Lk.Linked}, K.P2(Tt.Right(Con{t, rest}, rt), K.P2(Tt.Told(Con{t, rest}, rt), K.P2({En.Last.odd(la) == Tt.Odd(Con{t, rest}, rt) : List<&2, Nt.Home>},
        K.P2({En.Last.start(la) == Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}) : List<&2, Nt.Home>}, K.P2(St.Good(En.Last.changes(la)), K.P2(Table(En.Last.homes(la), Tn.Turns.homes(Con{t, rest})), Stay(Tn.Turns.homes(Con{t, rest}), la, st))))))))

''')
new=sub(new,'  Kept.in(ts, En.Engine.last(Op.run(h, n)), Op.run(h, n))\n',f'  Kept.in(ts, En.Engine.last(Op.run(h, n)), Op.run(h, n), {RT})\n')
o=getdef(new,'Turned')[0]; k=o.index('  K.P2(')
new=sub(new,o,o[:k]+'''  +rt = Op.Seed.runtime(Ob.Obj, n)
  K.P2({st == En.Engine.with(Op.run(g, n), la) : En.Engine}, K.P2({Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, K.P2(After(us, ts), K.P2({qs == Tu.Out.patches(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) : List<&2, Lk.Patch>},
    K.P2({ok == Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) : Bool}, K.P2(Tt.Asked(t, us, rt), K.P2(Tt.Right(us, rt), K.P2(Tt.Told(Con{t, us}, rt),
      K.P2({Tn.Turn.runtime(t) == Start(rt, Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, K.P2({Tn.Turns.homes(Con{t, us}) == Fresh.homes(rt, Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)},
        K.P2(Asked(n, h, ds, g), Unless(Bool.not(ok), Kept(n, Con{Op.Op.last{False{}, la}, g}, Con{t, us})))))))))))))

''')
o=getdef(new,'Tested')[0]; new=sub(new,o,o.replace('K.P2(Program(g, hs, ss, f, ds), K.P2(Tn.Odd(g, En.Edits.odd(es, En.Last.odd(la))), Stay(g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, st))))','K.P2(Program(g, hs, ss, f, ds), Stay(g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, st)))'))
assert 'Tn.Odd' not in new
new=imp(imp(new,'./told.bend','Tt'),'../../../Targets/shared/proofs/turns.bend','Tu')
i=new.index('# Law 1 (spec.bend) follows'); j=new.index('import Base')
new=new[:i]+'''# Law 1 (spec.bend) follows from these laws and from those of the linker (link_laws.bend).
# They do not rest on each other:
#
#   C  a_compile_is_a_turn       a compile links the program of its book
#      a_move_keeps_the_turns    and a load or an edit keeps this so
#      a_fresh_program_is_new    a fresh compile has each home once
#
# These speak of the engine alone. They follow from these:
#
#   D  the tables                the engine has what a fresh compile of its book makes
#   E  one_program               homes that the start reaches, and that miss none, are one set
#      the_fresh_program, the_walked_program, a_tested_program
#                                each compile finds such homes
#      the_search_only_asks      what the search proposes needs no proof: it is tested

'''+new[j:]
wr('laws.bend',new)
# ---------------------------------------------------------------- link_laws.bend (WASM)
im=head[head.index('import Base'):]
PL=PL.replace(' Op.Fresh.book(',' Op.Fresh.book(')
q=lambda s:re.sub(r'(?<![\w.])(Start|Fresh\.homes|Bytes|Object|Asked|Unless)\(',r'La.\1(',s)
link='''# The engine: the linker after any turns
# ======================================
#
#   A  one_module                a program has one module, whatever the turns were
#   B  the_host_has_the_module   what a turn does not send is as it was
#      the_plain_program         the program of a book without the optimizer
#
# They follow from what a program is after any turns:
#
#   F  the_turns_*               its homes, objects, labels, pages and numbers

'''+im.rstrip()+'\nimport ./laws.bend as La\n\n'+q(AB)+'# The plain program\n# -----------------\n\n'+q(PL)+F
wr('link_laws.bend',link)
# ---------------------------------------------------------------- turns.bend (WASM)
t=rd('turns.bend')
t=sub(t,'def Turn.odd(t: Turn()) -> List<&2, Nt.Home>:\n  Tu.Turn.odd(Ob.Obj, Ob.Obj, t)\n','''# the homes that name hidden functions of others, after this turn
def Turn.odd(t: Turn()) -> List<&2, Nt.Home>:
  match t:
    case Tu.Turn{_, es, _, os}:
      En.Edits.odd(es, os)
''')
for n in('Uses','Used'): t=cut(t,n)
t=t.replace('K.P2(Used(','K.P2(Tt.Used('); t=imp(t,'./told.bend','Tt'); wr('turns.bend',t)
# ---------------------------------------------------------------- prog_held.bend
t=rd('prog_held.bend')
t=cut(cut(t,'odd'),'kept.odd')
t=t.replace('-st: En.Engine, k: La.Kept.in(Con{t, r}, la, st))','-st: En.Engine, -rt: Ob.Obj, k: La.Kept.in(Con{t, r}, la, st, rt))').replace('Last(c), Old(c), given.kept(c, g))','Last(c), Old(c), Op.Seed.runtime(Ob.Obj, Seed(c)), given.kept(c, g))')
for a,b in(('  (_, (_, (_, (_, (a, _))))) = k\n','  (_, (_, (_, (_, (_, (a, _)))))) = k\n'),('  (_, (_, (_, (_, (_, (a, _)))))) = k\n  a\n\ndef kept.stay','  (_, (_, (_, (_, (_, (_, (a, _))))))) = k\n  a\n\ndef kept.stay'),('  (_, (_, (_, (_, (_, (_, a)))))) = k\n','  (_, (_, (_, (_, (_, (_, (_, a))))))) = k\n')): t=sub(t,a,b)
wr('prog_held.bend',t)
# ---------------------------------------------------------------- prog_test.bend
t=rd('prog_test.bend')
i=t.index('# Hidden functions\n# ---'); j=t.index('# The law\n# ---'); t=t[:i]+t[j:]
o=getdef(t,'tested')[0]; n=o.replace('K.P2(Tn.Odd(Prog(c), En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))), La.Stay(Prog(c), Co.Last{l, H.Hs(c), k, H.Ss(c), os, Co.Picked.empty()}, H.New(c)))','La.Stay(Prog(c), Co.Last{l, H.Hs(c), k, H.Ss(c), os, Co.Picked.empty()}, H.New(c))').replace('(odd(Prog(c), c, g, alls(c)), stay(Prog(c), c, g, l, k, os, alls(c)))','stay(Prog(c), c, g, l, k, os, alls(c))'); assert n!=o and 'odd(' not in n; t=t.replace(o,n)
o=getdef(t,'reg.if')[0]
n=re.sub(r's: E\.Says\(Es\(c\), H\.Reg\(c\), i, 0n, Ob\.Body\.filler\(\), ','s: Tu.Said(Ob.Obj, G.After(Ob.Obj, Es(c), i, G.Get(Ob.Obj, H.Reg(c), i)), G.Get(Ob.Obj, H.Reg(c), i), ',o)
n=n.replace('    case True{} Tuple{_, Tuple{_, Tuple{a, _}}}:\n','    case True{} a:\n').replace('    case False{} Tuple{_, Tuple{_, a}}:\n','    case False{} a:\n'); assert 'Tuple' not in n; t=t.replace(o,n)
t=sub(t,'(%edited(H.Us(c), c, Nil{}, i) : E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), _); E.says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), fair(c, g)))','(%edited(H.Us(c), c, Nil{}, i) : Tu.Said(Ob.Obj, G.After(Ob.Obj, Es(c), i, G.Get(Ob.Obj, H.Reg(c), i)), G.Get(Ob.Obj, H.Reg(c), i), _); Tu.said(Ob.Obj, Es(c), H.Reg(c), i, G.Get(Ob.Obj, H.Reg(c), i), fair(c, g)))')
wr('prog_test.bend',t)
# ---------------------------------------------------------------- turn_move.bend
t=rd('turn_move.bend'); o=getdef(t,'kept')[0]
n=o.replace('En.Engine.last(Old(n, h)), Old(n, h))) -> La.Kept.in(ts, En.Engine.last(New(n, h, m)), New(n, h, m)):',f'En.Engine.last(Old(n, h)), Old(n, h), {RT})) -> La.Kept.in(ts, En.Engine.last(New(n, h, m)), New(n, h, m), {RT}):')
n=n.replace('      (k3, q3) = q2\n','      (kt, qt) = q2\n      (k3, q3) = qt\n').replace('En.Last.linked(la), Tn.Turns.linked(ts0), el, k1)',f'En.Last.linked(la), Tt.Linked(ts0, {RT}), el, k1)')
n=n.replace('(k2,\n        ((%Equal.sym(List<&2, Nt.Home>, En.Last.odd(lb), En.Last.odd(la), eo) : Tn.Odd(Tn.Turns.homes(ts0), _); k3), (',f'(k2, (kt,\n        (Equal.trans(List<&2, Nt.Home>, En.Last.odd(lb), En.Last.odd(la), Tt.Odd(ts0, {RT}), eo, k3), (')
n=n.rstrip()+')\n\n'; assert n.count('Tt.')==2; t=t.replace(o,n); t=imp(t,'./told.bend','Tt'); wr('turn_move.bend',t)
