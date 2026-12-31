# formulas: tuples. atoms: ('a', name, args...) args are terms: strings (U32 or Who vars, constants one two out)
def a(n,*x): return ('a',n)+x
T=('t',)
def no(x): return ('not',x)
def an(*x):
    r=x[-1]
    for y in reversed(x[:-1]): r=('and',y,r)
    return r
def orr(*x):
    r=x[-1]
    for y in reversed(x[:-1]): r=('or',y,r)
    return r
def so(x,y): return ('so',x,y)
def same(x,y): return ('same',x,y)
def ite(c,x,y): return ('if',c,x,y)
WHO={'one':'L.Who.one{}','two':'L.Who.two{}','out':'L.Who.out{}'}
# kind: which state the atom reads, then the Bend call. l: link, x: context
ATOMS={
 # calls
 'P':('l','I.c.has({0}, {1})'),'O':('l','I.c.open({0}, {1})'),'F':('l','I.c.from({0}, {1}, {2})'),'T':('l','I.c.ticket({0}, {1}, {2})'),
 'U':('l','I.c.under({0}, {1}, {2})'),'Ui':('l','I.c.is_part({0}, {1})'),'R':('l','I.c.root({0}, {1}, {2})'),'Ri':('l','I.c.is_rooted({0}, {1})'),
 'N':('l','I.c.new({0}, {1}, {2})'),'A':('l','I.c.at({0}, {1}, {2})'),'S':('l','I.c.stop({0}, {1}, {2})'),'Z':('l','I.c.idle({0}, {1})'),
 'G':('l','I.c.goes({0}, {1})'),'Sp':('l','I.c.stops({0}, {1})'),'Nr0':('l','I.c.near({0}, {1})'),
 'An':('l','I.c.silent({0}, {1})'),'Av':('l','I.c.value({0}, {1}, {2})'),'K':('l','I.c.node({0}, {1}, {2})'),
 'Pt':('l','I.c.part({0}, {1}, {2})'),'Aw':('l','I.c.away({0}, {1}, {2})'),
 # sides
 'Tk':('l','I.s.open({0}, {1}, {2}, {3})'),'Wk':('l','I.s.work({0}, {1}, {2})'),'Nr':('l','I.s.near({0}, {1}, {2})'),'Aws':('l','I.s.awaits({0}, {1}, {2})'),
 'Fs':('l','I.s.first({0}, {1}, {2})'),'Qa':('l','I.s.answers({0}, {1}, {2})'),'Qs':('l','I.s.submits({0}, {1}, {2})'),'Qc':('l','I.s.cancels({0}, {1}, {2})'),
 'D':('l','I.s.dead({0}, {1})'),'Rn':('l','I.s.runs({0}, {1})'),'Nm':('l','I.s.named({0}, {1}, {2})'),'Wak':('l','I.s.wakes({0}, {1}, {2})'),
 'Wu':('l','I.s.waits_user({0}, {1})'),'Wd':('l','I.s.word({0}, {1})'),
 'Ce':('l','I.s.cell({0}, {1}, {2}, {3})'),'Ha':('l','I.s.has({0}, {1}, {2}, {3})'),'Ky':('l','I.s.key({0}, {1}, {2}, {3})'),
 'M':('l','L.Link.main({0})'),'Nd':('l','I.l.node({0}, {1})'),'Kd':('l','I.l.kid({0}, {1}, {2})'),
 'Of':('ld','I.d.offer({0}, {1}, {2})'),'Avok':('ld','I.d.answer({0}, {1}, {2})'),
 'It':('d','I.d.item({0}, {1})'),'Vl':('d','I.d.value({0}, {1})'),
 # what is allowed for a while
 'Xs':('x','I.x.stops({0}, {1})'),'Xt':('x','I.x.tidies({0}, {1})'),'Xr':('lx','I.x.freed({0}, {1}, {2})'),'Xp':('x','I.x.parts({0}, {1})'),'Xo':('x','I.x.over({0}, {1})'),'Xd':('x','I.x.dies({0}, {1})'),'Ra':('x','I.x.row_a({0}, {1}, {2})'),'Rs':('x','I.x.row_s({0}, {1}, {2})'),'Rc':('x','I.x.row_c({0}, {1}, {2})'),'Rf':('x','I.x.row_f({0}, {1}, {2})'),'Xf':('x','I.x.is_freed({0}, {1})'),'Xa':('x','I.x.outs({0}, {1})'),'Xb':('x','I.x.bares({0}, {1})'),
  'Lw':('g','I.g.less({0}, {1}, {2})'),
 'E':('','U32.is_eq({0}, {1})'),'W':('','L.Who.is_same({0}, {1})'),
}
v,c,k,r='v','c','k','r'
run=lambda c,v:orr(a('N',c,v),a('A',c,v),a('S',c,v))
wth=lambda c,v:orr(a('A',c,v),a('S',c,v))
P=lambda c:a('P',c)
O=lambda c:a('O',c)
CL=[
 ('lives','a call stays while somebody counts on it, or runs it',so(P(c),orr(O(c),no(a('Z',c)),a('Xt',c)))),
 ('own','nobody runs a call of his own',so(a('F',c,v),no(run(c,v)))),
 ('top','a call of the outside is a part of nothing, and only a helper gets one',so(a('F',c,'out'),an(no(a('M')),no(a('Ui',c)),no(a('Ri',c))))),
 ('rooted','only main has offers that are a part of no call of the outside',so(an(P(c),no(a('F',c,'out'))),same(a('Ri',c),no(a('M'))))),
 ('parent','only main has offers that are a part of nothing',so(an(P(c),no(a('F',c,'out'))),same(a('Ui',c),no(an(a('M'),a('F',c,'one')))))),
 ('main','main runs no call',so(a('M'),no(run(c,'one')))),
 ('ticket','the ticket k of an open call names it',so(an(O(c),a('F',c,v),a('T',c,k)),a('Tk',v,k,c))),
 ('names','a ticket names an open call',so(a('Tk',v,k,c),an(O(c),a('F',c,v),a('T',c,k)))),
 ('work','the work of a side is the calls that it runs',same(a('Wk',v,c),run(c,v))),
 ('under','the call k that c is a part of is still with the one who offered c',so(an(O(c),a('U',c,k),a('F',c,v)),wth(k,v))),
 ('listed','and it lists c',so(an(O(c),a('U',c,k)),orr(a('Pt',k,c),a('Xp',c)))),
 ('from_root','and both have one root',so(an(O(c),a('U',c,k)),same(a('R',c,r),ite(a('F',k,'out'),a('E',k,r),a('R',k,r))))),
 ('rank','the parts have an order, so there are no rings',so(an(O(c),a('U',c,k)),a('Lw',k,c))),
 ('parts','what a call lists is open, and a part of it',so(a('Pt',c,k),an(O(k),a('U',k,c)))),
 ('away','a root lists the calls that the outside has',so(P(c),same(a('Aw',c,k),an(a('R',k,c),wth(k,'out'))))),
 ('root','the outside has parts only of its open calls',so(an(a('R',c,k),wth(c,'out')),an(O(k),a('F',k,'out')))),
 ('submit','v will hear of a new call',so(an(a('N',c,v),no(a('Xd',v))),orr(a('Qs',v,c),a('Rs',v,c)))),
 ('cancel','v will hear that nobody needs the call',so(an(a('S',c,v),no(a('Xd',v))),orr(a('Qc',v,c),a('Rc',v,c)))),
 ('heard','v will hear the answer',so(an(O(c),a('F',c,v),no(a('An',c)),no(a('Xd',v))),orr(a('Qa',v,c),a('Ra',v,c)))),
 ('first','an answer that v waits for by its name comes first',so(an(no(a('Rn',v)),no(a('Xo',v)),no(a('Xd',v)),O(c),a('F',c,v),no(a('An',c)),a('Aws',v,c)),orr(a('Fs',v,c),a('Rf',v,c)))),
 ('firsts','an answer that comes first is one that v waits for',so(orr(a('Fs',v,c),a('Rf',v,c)),a('Aws',v,c))),
 ('near','an offer that the other role has is near',so(an(no(a('W',v,'out')),no(a('Xd',v)),O(c),a('F',c,v),a('An',c),a('Nr0',c)),a('Nr',v,c))),
 ('goes','an open offer without an answer is with somebody',so(an(O(c),a('An',c)),orr(a('G',c),a('Xt',c),a('Xr',c)))),
 ('stopped','a part of a call that nobody needs has its answer',so(an(O(c),a('U',c,k),a('Sp',k)),orr(no(a('An',c)),a('Xs',c),a('Xp',c)))),
 ('silent','somebody needs the answer of a call that goes on',so(a('G',c),orr(an(O(c),a('An',c)),a('Xs',c)))),
 ('named','the calls that a role waits for are open, and it looks at those that the other role has',so(an(no(a('Rn',v)),no(a('Xo',v)),a('Nm',v,c)),an(a('Aws',v,c),O(c),a('F',c,v),so(an(a('An',c),a('Nr0',c)),a('Wak',v,c))))),
 ('awaits','v awaits only what it named',so(a('Aws',v,c),a('Nm',v,c))),
 ('dead','a role that ended has nothing more',so(an(a('D',v),no(a('Xd',v))),an(no(a('Ce',v,c,k)),no(a('Ky',v,c,k)),no(a('Tk',v,c,k)),no(a('Wk',v,c)),no(a('Rn',v))))),
 ('word','only main hears the user, and only while it waits for that',so(orr(a('Wd',v),an(a('Wu',v),no(a('Rn',v)))),an(a('M'),a('W',v,'one'),a('Wu',v)))),
 ('key_node','the block of a key is there',so(a('Ky',v,c,k),a('Nd',k))),
 ('cell_node','so is that of a cell, which knows its cell. The outside has the number of the block for a cell',so(a('Ce',v,c,k),an(a('Nd',k),a('Ha',v,k,c),so(a('W',v,'out'),a('E',k,c))))),
 ('node_cell','a block has no cell but its own',so(a('Ha',v,k,c),a('Ce',v,c,k))),
 ('call_node','the block of a call is there',so(a('K',c,k),a('Nd',k))),
 ('answer_node','and that of an answer',so(a('Av',c,k),a('Nd',k))),
 ('offer','the block of a call says a call',so(P(c),a('Of',c))),
 ('value','that of an answer says a value',so(P(c),a('Avok',c))),
 ('item','each block says something',so(a('Nd',c),a('It',c))),
 ('kids','the children of a block are there, and are values',so(a('Kd',c,k),an(a('Nd',k),a('Vl',k)))),
 ('ends','what is to be stopped is open, or is to be taken out',so(a('Xs',c),orr(O(c),a('Xt',c),no(P(c))))),
 ('offs','who offered a call that is to be closed does not wait for it by its name',so(an(a('Xp',c),a('F',c,v),a('Nm',v,c)),orr(a('Rn',v),a('Xo',v)))),
 ('outs','the calls outside of a root that is freed are still to be freed',so(an(a('Xf',c),a('Aw',c,k)),a('Xa',k))),
 ('outed','what is still to be freed is outside, and its root is freed',so(an(a('Xa',c),P(c)),an(a('Xr',c),orr(a('Z',c),run(c,'out'))))),
 ('alone','the outside waits for nothing by its name',no(a('Nm','out',c))),
 ('bares','a call that is over lists nothing',so(a('Xb',c),no(a('Pt',c,k)))),
]
def bend(f,st):  # st: names of the states: dict l,d,x
    if f[0]=='a':
        kind,txt=ATOMS[f[1]]; args=[st[q] for q in kind]+[WHO.get(z,z) for z in f[2:]]
        return txt.format(*args)
    if f[0]=='t': return 'True{}'
    s=[bend(z,st) for z in f[1:]]
    return {'not':'Bool.not(%s)','and':'(%s && %s)','or':'(%s || %s)','so':'Tt.so(%s, %s)','same':'Tt.same(%s, %s)','if':'Tt.pick(%s, %s, %s)'}[f[0]]%tuple(s)
def atoms(f,out=None):
    out=[] if out is None else out
    if f[0]=='a':
        if f not in out: out.append(f)
    else:
        for z in f[1:]: atoms(z,out)
    return out
