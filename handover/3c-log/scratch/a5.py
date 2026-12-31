# The linker side of WASM: the general turn statement in its own words, and the users of the moved laws
import re,glob
exec(open('SCRATCH/a2.py',encoding='utf8').read().split('# ---------------------------------------------------------------- laws.bend')[0])
S='WORKTREE/src/'; P0='SCRATCH/'
HID=open(P0+'hid.txt',encoding='utf8').read(); IMH=open(P0+'hid_im.txt',encoding='utf8').read()
RTN='Op.Seed.runtime(Ob.Obj, n)'
t='''# The engine: its turns in the words of the WASM linker
# =====================================================
#
# The engine speaks of any linker (told.bend). Here its turns are those of turns.bend: the same
# program, patches and homes to look at again, and turns that are right.

'''+IMH.rstrip()+'''
import ./told.bend as Tt
import ./turn_next.bend as Ne
import ../../../Targets/shared/proofs/turns.bend as Tu

'''+HID.rstrip()+'''

# The same program
# ----------------

def linked.is(ts: Tn.Turns(), +rt: Ob.Obj) -> {Tt.Linked(ts, rt) == Tn.Turns.linked(ts) : Lk.Linked}:
  match ts:
    case Nil{}:
      {==}
    case Con{Tu.Turn{+r, +es, +us, +os}, +rest}:
      Equal.cong(Lk.Linked, Lk.Linked, l => Lk.Step.linked(Lk.Linked.step(l, r, es)), Tt.Linked(rest, rt), Tn.Turns.linked(rest), linked.is(rest, rt))

def fits.is(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj) -> {Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}:
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      Equal.cong(Lk.Linked, Bool, l => Lk.Linked.fits(Lk.Step.linked(Lk.Linked.step(l, r, es))), Tt.Linked(us, rt), Tn.Turns.linked(us), linked.is(us, rt))

def patches.is(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj) -> {Tu.Out.patches(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>}:
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      Equal.cong(Lk.Linked, List<&2, Lk.Patch>, l => Tn.Step.patches(Lk.Linked.step(l, r, es), ws, En.Edits.odd(es, os)), Tt.Linked(us, rt), Tn.Turns.linked(us), linked.is(us, rt))

# Homes that name hidden functions
# --------------------------------

# after the turns ts, each home that names one is among those to look at again
def odd.all(ts: Tn.Turns(), +rt: Ob.Obj, told: Tt.Told(ts, rt)) -> Tn.Odd(Tn.Turns.homes(ts), Tt.Odd(ts, rt)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{Tu.Turn{+r, +es, +ws, +os}, +rest}:
      (eo, (_, more)) = told
      odd(es, Tn.Turns.homes(rest), os, (%Equal.sym(List<&2, Nt.Home>, os, Tt.Odd(rest, rt), eo) : Tn.Odd(Tn.Turns.homes(rest), _); odd.all(rest, rt, more)))

def odd.of(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, o: Tn.Odd(Tn.Turns.homes(Con{t, us}), Tt.Odd(Con{t, us}, rt))) -> Tn.Odd(Tn.Turns.homes(Con{t, us}), Tn.Turn.odd(t)):
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      o

# Turns that are right
# --------------------

def chosen(+t: Tn.Turn(), us: Tn.Turns(), k: Tt.Known(t, us), o: Tn.Odd(Tn.Turns.homes(Con{t, us}), Tn.Turn.odd(t))) -> Tn.Chosen(t, us):
  match us:
    case Nil{}:
      Unit{}
    case Con{u, rest}:
      (k, o)

def told.chosen(+t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +told: Tt.Told(Con{t, us}, rt)) -> Tn.Chosen(t, us):
  (_, (k, _)) = told
  chosen(t, us, k, odd.of(t, us, rt, odd.all(Con{t, us}, rt, told)))

# FACT: turns that are right for the engine are right for this linker
def right.is(ts: Tn.Turns(), +rt: Ob.Obj, r: Tt.Right(ts, rt), +told: Tt.Told(ts, rt)) -> Tn.Right(ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +us}:
      ((fair, _), (fits, more)) = r
      (_, (_, told2)) = told
      (fair, ((%fits.is(t, us, rt) : {_ == True{} : Bool}; fits), (told.chosen(t, us, rt, told), right.is(us, rt, more, told2))))

# A compile
# ---------

# the turn t after the turns us, which gives the patches qs, and the engine with the last
# program la after the operations g
def Turned(+qs: List<&2, Lk.Patch>, +st: En.Engine, +ok: Bool, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(), +us: Tn.Turns()) -> Data:
  K.P2({st == En.Engine.with(Op.run(g, n), la) : En.Engine}, K.P2({Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, K.P2(La.After(us, ts), K.P2({qs == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>},
    K.P2({ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, K.P2(Tu.Fair(Ob.Obj, Tn.Turn.edits(t), Tn.Turns.homes(us)), K.P2(Tn.Chosen(t, us), K.P2(Tn.Right(us),
      K.P2({Tn.Turn.runtime(t) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, K.P2({Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)},
        K.P2(La.Asked(n, h, ds, g), La.Unless(Bool.not(ok), La.Kept(n, Con{Op.Op.last{False{}, la}, g}, Con{t, us})))))))))))))

def Ends(c: La.Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns()) -> Data:
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => Sigma<&2, &2, Co.Last<Ob.Obj, Lk.Linked>, la => Sigma<&2, &2, Tn.Turn(), t => Sigma<&2, &2, Tn.Turns(), us => Turned(qs, st, ok, n, h, ds, ts, g, la, t, us)>>>>

def ends(c: La.Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), e: La.Ends(c, n, h, ds, ts)) -> Ends(c, n, h, ds, ts):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      +rt = Op.Seed.runtime(Ob.Obj, n)
      (+g, (+la, (+t, (+us, (e1, (ek, (a, (eq, (eo, (asked, (right, (+told, (er, (eh, (ew, kept))))))))))))))) = e
      (fair, _) = asked
      (_, (_, told2)) = told
      (g, (la, (t, (us, (e1, (ek, (a, (Equal.trans(List<&2, Lk.Patch>, qs, Tu.Out.patches(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)), Tn.Turn.patches(t, us), eq, patches.is(t, us, rt)),
        (Equal.trans(Bool, ok, Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)), Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo, fits.is(t, us, rt)),
          (fair, (told.chosen(t, us, rt, told), (right.is(us, rt, right, told2), (er, (eh, (ew, kept)))))))))))))))

# FACT: a compile is one turn more, or the first one of a program from nothing
def compile.turn(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +ts: Tn.Turns(), kept: La.Kept(n, h, ts)) -> Ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts):
  ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts, La.a_compile_is_a_turn(n, h, ds, same, ts, kept))
'''
wr('link_turns.bend',t)
# the patches of a step, over any step
u=rd('turns.bend')
o=getdef(u,'Turn.patches')[0]
u=u.replace(o,'''def Step.patches(+s: Lk.Step, us: Users(), os: List<&2, Nt.Home>) -> List<&2, Lk.Patch>:
  Lk.Step.patches(s, En.Step.homes(s, us, os))

# what the host gets
def Turn.patches(+t: Turn(), ts: Turns()) -> List<&2, Lk.Patch>:
  +s = Turn.step(t, ts)
  Lk.Step.patches(s, En.Step.homes(s, Turn.users(t), Turn.odd(t)))

''')
wr('turns.bend',u)
LL={m for m in re.findall(r'^(?:def|law) ([\w.]+)',rd('link_laws.bend'),re.M)}; 
import os
LT={'Turned','Ends'}
for f in glob.glob(S+'**/*.bend',recursive=True):
    f=f.replace('\\','/'); s=open(f,encoding='utf8').read()
    m=re.search(r'^import (\S*proofs/laws\.bend|\./laws\.bend) as (\w+)$',s,re.M)
    if not m or 'Incremental/Engine' not in os.path.normpath(os.path.join(os.path.dirname(f),m[1])).replace('\\','/'): continue
    b=f.split('/')[-1]
    if b in('link_laws.bend','link_turns.bend','turn_of.bend','turn_compile.bend','turn_next.bend','makes.bend'): continue
    a=m[2]; s0=s
    ll=[n for n in LL if re.search(r'(?<![\w.])'+a+r'\.'+n+r'(?![\w.])',s)]
    if ll:
        al='Li'; assert ' as Li\n' not in s
        s=re.sub(r'(?<![\w.])'+a+r'\.('+'|'.join(sorted(map(re.escape,ll),key=len,reverse=True))+r')(?![\w.])',al+r'.\1',s)
        s=s.replace(m[0],m[0]+'\nimport '+m[1].replace('laws.bend','link_laws.bend')+' as '+al,1)
    if re.search(r'(?<![\w.])'+a+r'\.(Turned|Ends|a_compile_is_a_turn)(?![\w.])',s) and b!='group_work.bend':
        s=re.sub(r'(?<![\w.])'+a+r'\.(Turned|Ends)(?![\w.])',r'Lt.\1',s); s=re.sub(r'(?<![\w.])'+a+r'\.a_compile_is_a_turn\(',r'Lt.compile.turn(',s)
        s=s.replace(m[0],m[0]+'\nimport '+m[1].replace('laws.bend','link_turns.bend')+' as Lt',1)
    if s!=s0: open(f,'w',encoding='utf8',newline='').write(s); print(b,len(ll))
# group_work: one more field, and the kept parts in logs.bend
g=rd('group_work.bend'); o=getdef(g,'after.ends')[0]; print(o[-900:])
p=S+'Session/Server/proofs/logs.bend'; s=open(p,encoding='utf8').read(); s=sub(s,'Ph.kept.stay(t, us, En.Engine.last(st), st, kept)','Ph.kept.stay(t, us, En.Engine.last(st), st, Op.Seed.runtime(Ob.Obj, n), kept)'); open(p,'w',encoding='utf8',newline='').write(s)
