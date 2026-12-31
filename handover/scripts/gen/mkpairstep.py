# Writes src/Targets/Pair/proofs/link/pair_step.bend: each def has the machines of both roles as templates. $D: their declaration, $G: their use, $P: with the parts
import re
P='src/Targets/Pair/proofs/link/pair_step.bend'
BY='T.Bytes()'
RD='%s -> Nat -> Nat -> Maybe<&2, T.Bytes()>'
DR='H.Live -> Bool -> Nat -> %s -> T.Bytes() -> Maybe<&2, H.Pulse<%s>>'
D='~A: Data, ~B: Data, ~read_a: '+RD%'A'+', ~read_b: '+RD%'B'+', ~drive_a: '+DR%('A','A')+', ~drive_b: '+DR%('B','B')+', ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach'
G='~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b'
PD=D+', ~ps: Parts(~A, ~B, ~read_a, ~read_b)'
PG=G+', ~ps'
GA='~A, ~read_a, ~drive_a, ~gives_a, ~takes_a'
GB='~B, ~read_b, ~drive_b, ~gives_b, ~takes_b'
o=open('handover/scripts/gen/pair_step.tpl').read()
# {{one two: text}} is written once for each role
R={'one':dict(w='L.Who.one{}',v='L.Who.two{}',X='A',Y='B',x='a',y='b',GX=GA,GY=GB,me='one',he='two',lead='Pp.Env.main(e)',other='False{}',ha='ha',hb='hb',due='Pp.Env.one(e)',tp='tp',tq='down(tp)',tn='down(tp)'),
   'two':dict(w='L.Who.two{}',v='L.Who.one{}',X='B',Y='A',x='b',y='a',GX=GB,GY=GA,me='two',he='one',lead='False{}',other='Pp.Env.main(e)',ha='hb',hb='ha',due='Pp.Env.two(e)',tp='None{}',tq='None{}',tn='tp')}
def choose(t,k):
    # ?one{{text}} stays only for role one
    out=''; i=0
    while True:
        m=re.compile(r'\?(one|two)\{\{').search(t,i)
        if not m: return out+t[i:]
        out+=t[i:m.start()]; d=2; j=m.end()
        while d: d+={'{':1,'}':-1}.get(t[j],0); j+=1
        if m.group(1)==k: out+=choose(t[m.end():j-2],k)
        i=j
def both(m):
    out=''
    for k in ('one','two'):
        t=m.group(1)
        t=choose(t,k)
        for a,b in R[k].items(): t=t.replace('@'+a+'@',b)
        out+=t
    return out
o=re.sub(r'\n<<BOTH\n(.*?)\n>>BOTH(?=\n)',lambda m:'\n'+both(m),o,flags=re.S)
o=o.replace('$PD',PD).replace('$PG',PG).replace('$D',D).replace('$GA',GA).replace('$GB',GB).replace('$G',G)
NS=[('hear','Pp.Hear(Unit{})'),('hear.calm','Pp.Hear.calm(Unit{})'),('act','Pp.Act(Unit{})'),('act.calm','Pp.Act.calm(Unit{})'),('wake','Pp.Wake(Unit{})'),('wake.calm','Pp.Wake.calm(Unit{})'),('died','Pp.Died(Unit{})'),('died.calm','Pp.Died.calm(Unit{})'),
('fell','Pp.Fell(Unit{})'),('taken.calm','Pp.Taken.calm(Unit{})'),('told.one','Pp.Told(~A, ~read_a)'),('told.two','Pp.Told(~B, ~read_b)'),('told.calm','Pp.Told.calm(Unit{})'),('give','Pp.Give(Unit{})'),('give.calm','Pp.Give.calm(Unit{})'),('clean','Pp.Clean(Unit{})'),('clean.calm','Pp.Clean.calm(Unit{})'),
('launch','Pp.Launch(Unit{})'),('launch.full','Pp.Launch.full(Unit{})'),('say','Pp.Say(Unit{})'),('say.full','Pp.Say.full(Unit{})')]
ac=''
for i,(n,t) in enumerate(NS):
    p='Tuple{x, _}' if i<len(NS)-1 else 'x'
    for _ in range(i): p='Tuple{_, '+p+'}'
    ac+=f"def get.{n}(~A: Data, ~B: Data, ~read_a: {RD%'A'}, ~read_b: {RD%'B'}, h: Parts(~A, ~B, ~read_a, ~read_b)) -> {t}:\n  match h:\n    case {p}:\n      x\n\ndef p.{n}({PD}) -> {t}:\n  get.{n}(~A, ~B, ~read_a, ~read_b, ps)\n\n"
o=o.replace('$ACCESS\n',ac)
open(P,'w').write(o)

# the role
SD='~Da: Data, ~Db: Data, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B'
SG='~Da, ~Db, ~start_a, ~start_b'
RP='src/Targets/Pair/proofs/link/pair_role.bend'
o=open('handover/scripts/gen/pair_role.tpl').read()
RDX='~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, '+D+', ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names'
RGX='~Da, ~Db, ~Sa, ~Sb, '+G+', ~size_a, ~size_b, ~start_a, ~start_b, ~names'
for a,b in [('$H',G[len('~A, ~B, '):]),('$SD',D+', '+SD),('$SG',G+', '+SG),('$RD',RDX),('$RG',RGX),('$PD',D+', ~ps: St.Parts(~A, ~B, ~read_a, ~read_b)'),('$PG',G+', ~ps'),('$D',D),('$G',G)]: o=o.replace(a,b)
open(RP,'w').write(o)

# P5 of a main pair
ND=', ~rank: L.Link -> Nat, ~most: Nat, ~bound: La.Bound(~rank, ~most), ~falls: La.Falls(~rank)'
NG=', ~rank, ~most, ~bound, ~falls'
PS=', ~ps: St.Parts(~A, ~B, ~read_a, ~read_b)'
o=open('handover/scripts/gen/pair_main.tpl').read()
for a,b in [('$MD',D+PS+ND),('$MG',G+', ~ps'+NG),('$ED',RDX+PS+', ~first: Pp.First(Unit{})'+ND),('$EG',RGX+', ~ps, ~first'+NG),('$H',G[len('~A, ~B, '):]),('$SG',G+', '+SG),('$RD',RDX),('$RG',RGX),('$PD',D+PS),('$PG',G+', ~ps'),('$D',D),('$G',G)]: o=o.replace(a,b)
open('src/Targets/Pair/proofs/link/pair_main.bend','w').write(o)
