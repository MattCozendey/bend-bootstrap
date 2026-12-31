exec(open('handover/scripts/gen/keep.py').read())
BASE='H.Base'
def loc_of(s): return {k:v for k,v in defs(s).items()}
K=open(P+'outs_keep.bend').read()
def kdefs(s):
    d={}
    for m in re.finditer(r'^def ([\w.]+)\(',s,re.M):
        ps=params(s,m.end())
        for k,p in enumerate(ps):
            if re.match(r'\s*[+-]?b: Base$',p): d[m.group(1)]=k
    return d
hk=kdefs(K); del hk['says.calls']
hk={k:v for k,v in hk.items() if k not in('has.of','Same.out','Base.calls','Base.has','old')}
r=open(P+'homes_row.bend').read()
r=r[:r.index('# LAW\ndef heard(')]
r=r.replace('./homes.bend','./outs_keep.bend').replace('import ./solo.bend as So0\n','')
r=r.replace('''# The outside stays empty while a row of a role is made, and in the message
# =========================================================================''','''# The outside does not get more while a row of a role is made
# ===========================================================''')
r=r.replace('''    case L.Who.out{}:
      g

def sent(''','''    case L.Who.out{}:
      K.ff(H.Fine(L.Runs.at{L.Who.out{}}), g)

def sent(''').replace('import ../../role.bend as Ro\n','import ../../../../Shared/proofs/kit.bend as K\nimport ../../role.bend as Ro\n')
r=freeb(r)
rl=loc_of(r)
r2=conv(r,rl,{'H':hk})
open(P+'outs_keep_row.bend','w').write(r2.rstrip('\n')+'\n')
t=open(P+'homes_step.bend').read()
t=t.replace('./homes.bend','./outs_keep.bend').replace('./homes_row.bend','./outs_keep_row.bend').replace('''# The outside stays empty in the other steps
# ==========================================''','''# The outside does not get more in the other steps
# ================================================''')
# the outside can hold a node here: then it is dropped
a=t.index('# the outside holds nothing\n'); b=t.index('def drop_from(')
t=t[:a]+t[b:]
t=t.replace('''      %Equal.sym(Bool, L.Link.holds(l, L.Who.out{}, n), False{}, held(l, n, H.none(v, l, h))) : H.Home(v, L.Link.offer_drop(_, l, L.Who.out{}, n))
      h''','''      dropped(L.Link.holds(l, L.Who.out{}, n), v, l, L.Who.out{}, n, h)''')
t=t.replace(', +g: H.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), h: H.Home(v, l)) -> H.Home(v, L.Link.offer_drop',', h: H.Home(v, l)) -> H.Home(v, L.Link.offer_drop')
t=t.replace('''      H.move(v, l, L.Link.set(l, w, s), h, At.set.calls(l, w, s), H.role.sides(l, w, s, g))''','''      H.set(v, l, w, s, h, drops.side(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}, H.places(l)))''')
t=t.replace(', n, {==}, h)',', n, h)').replace('import ./atoms.bend as At\n','')
t=t.replace('def dropped(','''def drops.side(s: L.Side, -x: L.Us(), -ws: List<&2, L.Who>) -> {H.side(L.Side.with_drops(s, x), ws) == H.side(s, ws) : H.Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dropped(''',1)
t=freeb(t)
t=t.replace('+yes = {L.Link','+j = {L.Link') if False else t
t2=conv(t,loc_of(t),{'H':hk,'R':rl})
open(P+'outs_keep_step.bend','w').write(t2)
