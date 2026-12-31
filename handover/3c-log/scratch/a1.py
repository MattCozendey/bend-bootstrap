import re
R='WORKTREE/src/Incremental/Engine/proofs/'
rd=lambda p:open(R+p,encoding='utf8').read()
def wr(p,t): open(R+p,'w',encoding='utf8',newline='').write(t)
def sub(t,a,b,n=1):
    assert t.count(a)>=1 and (n is None or t.count(a)==n),(t.count(a),a[:120]); return t.replace(a,b)
def cut(t,n):
    m=re.search(r'(?:^# [^\n]*\n)*^def '+re.escape(n)+r'\(.*?(?=\n\n|\Z)\n*',t,re.M|re.S); assert m,n; return t[:m.start()]+t[m.end():]
p='prog_items.bend'; t=rd(p)
E='List<&2, Be.Edit<Ob.Obj>>'
i=t.index('# the edits that a walk makes give this program\n'); j=t.index('# Two homes\n')
t=t[:i]+f'''# the edits that a walk with the items qs makes, the oldest first, then r
def Items.edits(-O: Data, qs: List<&2, H.Item<O>>, r: List<&2, Be.Edit<O>>) -> List<&2, Be.Edit<O>>:
  match qs:
    case Nil{{}}:
      r
    case Con{{H.Item{{s, k, v}}, rest}}:
      Items.edits(O, rest, Con{{Be.Edit{{Nt.Home.def{{s, k}}, None{{}}, Some{{S.Seen.obj(O, v)}}}}, r}})

# they give this program
def reg.edits(qs: List<&2, H.Item<Ob.Obj>>, +r: {E}) -> {{G.Reg.edits(Ob.Obj, Items.edits(Ob.Obj, qs, r), Nil{{}}) == G.Reg.edits(Ob.Obj, r, Reg(qs)) : G.Reg(Ob.Obj)}}:
  match qs:
    case Nil{{}}:
      {{==}}
    case Con{{H.Item{{+s, +k, +v}}, +rest}}:
      reg.edits(rest, Con{{Be.Edit{{Nt.Home.def{{s, k}}, None{{}}, Some{{S.Seen.obj(Ob.Obj, v)}}}}, r}})

'''+t[j:]
t=sub(t,'# no part of r is of the home of an item\n','# no edit of r is of the home of an item\n')
t=sub(t,'def Apart(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nb.Part>) -> Data:',f'def Apart(qs: List<&2, H.Item<Ob.Obj>>, +r: {E}) -> Data:')
t=sub(t,'Tu.Edited(Ob.Obj, Nb.Parts.edits(r), Nt.Home.def{s, k})','Tu.Edited(Ob.Obj, r, Nt.Home.def{s, k})')
t=sub(t,'+r: List<&2, Nb.Part>, a: Apart(ms, r), +n:',f'+r: {E}, a: Apart(ms, r), +n:'); t=sub(t,'-> Apart(ms, Con{Pt.Part{i, o}, r}):','-> Apart(ms, Con{Be.Edit{i, None{}, Some{o}}, r}):')
t=sub(t,'Tu.Edited(Ob.Obj, Nb.Parts.edits(r), g)','Tu.Edited(Ob.Obj, r, g)')
m=re.search(r'^def fair\.parts\(.*?(?=\n\n)',t,re.M|re.S); o=m[0]
n=o.replace('+r: List<&2, Nb.Part>',f'+r: {E}').replace('Nb.Parts.edits(r)','r').replace('Nb.Parts.edits(Wb.Items.parts(qs, r))','Items.edits(Ob.Obj, qs, r)').replace('+p = {Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)} : Nb.Part}','+p = {Be.Edit{Nt.Home.def{s, k}, None{}, Some{S.Seen.obj(Ob.Obj, v)}} : Be.Edit<Ob.Obj>}'); assert 'Nb.' not in n.split('\n')[0],n[:500]
t=t.replace(o,n); t=sub(t,'Tu.Fair(Ob.Obj, Nb.Parts.edits(Wb.Items.parts(qs, Nil{})), Nil{})','Tu.Fair(Ob.Obj, Items.edits(Ob.Obj, qs, Nil{}), Nil{})')
wr(p,t); print([l[:160] for l in t.split('\n') if 'Wb.' in l or 'Nb.' in l][:12])
p='prog_walk.bend'; t=rd(p)
i=t.index('def edits.are('); 
new='''# the edits of the homes of the items, in their table
def edits.same(qs: List<&2, H.Item<Ob.Obj>>, +all: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Be.Edit<Ob.Obj>>, f: Swb.Found(Ob.Obj, qs, all)) -> {Be.Edits.new(Ob.Obj, H.Items.homes(Ob.Obj, qs), H.Items.table(Ob.Obj, all), r) == I.Items.edits(Ob.Obj, qs, r) : List<&2, Be.Edit<Ob.Obj>>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, Wk.Seen{+o, +j, +p}}, +rest}:
      (a, b) = f
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +e = {Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), H.Items.find(Ob.Obj, all, h), Some{Wk.Seen{o, j, p}}, H.table.find(Ob.Obj, all, h), a) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)) == Some{Wk.Seen{o, j, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), Some{Wk.Seen{o, j, p}}, e) :
        {Be.Edits.new(Ob.Obj, H.Items.homes(Ob.Obj, rest), H.Items.table(Ob.Obj, all), Con{Be.Edit{h, None{}, Wk.Seen.obj(Ob.Obj, _)}, r}) == I.Items.edits(Ob.Obj, rest, Con{Be.Edit{h, None{}, Some{o}}, r}) : List<&2, Be.Edit<Ob.Obj>>}
      edits.same(rest, all, Con{Be.Edit{h, None{}, Some{o}}, r}, b)

'''
t=t[:i]+new+t[i:]; t=t.replace('Nb.Parts.edits(Wb.Items.parts(qs, Nil{}))','I.Items.edits(Ob.Obj, qs, Nil{})'); t=sub(t,'Wb.edits.all(qs, Swb.found.all(','edits.same(qs, qs, Nil{}, Swb.found.all(')
wr(p,t); print([l[:160] for l in t.split('\n') if 'Wb.' in l or 'Nb.' in l][:12])
