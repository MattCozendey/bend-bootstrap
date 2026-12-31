# makes src/Compiler/Native/proofs/logged.bend from leg.bend: the run up to its first jump, which also notes the address of each frame that it makes. From the root: python3 handover/inside/logged.py
import re
s=open('src/Compiler/Native/proofs/leg.bend').read()
run=s[s.index('def run(n: Nat'):s.index('# The result of the whole run')]
two=s[s.index('def two.word('):s.index('# FACT: a run is the one up to its first jump')]
last=s[s.index('def last(n: Nat'):s.index('# The function that comes')]
run=run.replace('w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))\n    case +n0 Nt.Ins.store','+w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))))\n    case +n0 Nt.Ins.store',1).replace('case +n0 Nt.Ins.cell{t, es, d}','case +n0 Nt.Ins.cell{+t, es, d}')
assert 'Log(' in run
def end(t,i):
    d=0
    while 1:
        d+=(t[i] in '([{')-(t[i] in ')]}'); i+=1
        if d==0: return i
i=run.index('case 1n+(+p) Nt.Ins.call{f, es, +d}:'); i=run.index('Nt.Res.words(',i); j=end(run,i+12); run=run[:i]+'Guard(f, '+run[i:j]+')'+run[j:]
i=run.index('case 1n+(+p) Nt.Ins.fix{'); i=run.index('Nt.Res.words(',i); j=end(run,i+12); run=run[:i]+'Guard(f, '+run[i:j]+')'+run[j:]
run=run.replace('case 1n+(+p) Nt.Ins.call{f, es, +d}','case 1n+(+p) Nt.Ins.call{+f, es, +d}').replace('case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}','case 1n+(+p) Nt.Ins.fix{o, x, y, a, +f, es, +d}')
for f in('jump','goto','done','need'): run=re.sub(r'(?<![\w.])'+f+r'\(','Leg.'+f+'(',run)
two=two.replace('Nt.Res.need','Leg.need')
two=re.sub(r'(?<![\w.])need(\.if)?\(',lambda m:'Leg.need'+(m[1] or '')+'(',two)
last=last.replace('Nt.Ins.run(','PLAIN(')
# the runs of the functions of a call are plain ones on both sides
last=last.replace('PLAIN(p, b, ws, s, fs)','Nt.Ins.run(p, b, ws, s, fs)').replace('PLAIN(','Leg.run(')
last=re.sub(r'Nt\.Res\.need\(','Leg.need(',last)
last=last.replace('P.Fn.run(p, f, ws, s, fs)','Leg.jump(p, f, ws, s)').replace('=> Nt.Res.ret{w, s},','=> Leg.done(w, s),')
last=re.sub(r'x => Nt\.Res\.goto\(Nt\.Fun\.named\(fs, Nt\.Wd\.fn\(x\)\), List\.length\(&2, Nt\.Wd, ws\), b => [^()]*\(p, b, ws, s, fs\)\)','x => Leg.goto(p, x, ws, s)',last)
for f in('jump','goto','done','need'): last=re.sub(r'(?<![\w.])'+f+r'\(','Leg.'+f+'(',last)
i=last.index('case +n0 Nt.Ins.cell'); j=last.index('case +n0 Nt.Ins.store'); c=last[i:j]
c=c.replace('w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))')
c=c.replace('+w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => +s2 => (%Equal.sym(Nt.Res, Strip(Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), Strip(run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), strip.log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))) : {Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs) == _ : Nt.Res}; last(n0, d, Nt.Wds.snoc(ls, w), s2, fs))')
last=last[:i]+c+last[j:]
i=last.index('case 1n+(+p) Nt.Ins.call{'); i=last.index('two.words(',i); j=end(last,i+9); w=last[i:j]
def parts(w):
    i=w.index('(')+1; d=0; k=i; a=[]
    for j in range(i,len(w)):
        c=w[j]
        if d==0 and c in ',)': a.append(w[k:j].strip()); k=j+1
        if c==')' and d==0: break
        d+=(c in '([{')-(c in ')]}')
    return a
def guard(w,l):
    a=parts(w); r='Nt.Res.words('+a[0]+', '+a[2]+')'
    return '(%Equal.sym(Nt.Res, Strip(Guard(f, '+r+')), Strip('+r+'), strip.guard(f, '+r+')) : {'+l+' == _ : Nt.Res}; '+w+')'
last=last[:i]+guard(w,'Nt.Res.words('+parts(w)[0]+', '+parts(w)[1]+')')+last[j:]
i=last.index('case 1n+(+p) Nt.Ins.fix{'); i=last.index(', two.words(',i)+2; j=end(last,i+9); w=last[i:j]; last=last[:i]+guard(w,'Nt.Res.words('+parts(w)[0]+', '+parts(w)[1]+')')+last[j:]
i=last.index('case 1n+(+p) Nt.Ins.fix{'); i=last.index('two.fix(',i); a=parts(last[i:]); assert a[5].startswith('_ => Nt.Res.words('),a[5]; last=last[:i]+last[i:].replace(a[5]+', fs','_ => Guard(f, '+a[5][5:]+'), fs',1)
last=last.replace('def last(','def strip(',1).replace(' last(',' strip(').replace('=> last(','=> strip(').replace('; last(','; strip(').replace('(last(','(strip(').replace(', last(',', strip(')
W='ptr{_, _, _, _} ctor{_} odd{_} lab{_} rfl{} opq{} nil{} nat{_} word{_, _} u32{_} fun{_} exp{_} none{} hdr{_, _} fwd{_} adr{_} num{_} arr{_, _, _, _} slot{_, _} raw{_}'
W=re.findall(r'\w+\{[^}]*\}',W)
out='''# A run up to its first jump, with the frames that it makes
# =========================================================
#
# run is Leg.run of ./leg.bend, and when it ends with a jump, its result begins with the address of each frame that it made, from the first one on (Logs). FACT strip: without them it is Leg.run. So what the lemmas on blocks say of a
# run can also say where its frames are. Made by handover/inside/logged.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./leg.bend as Leg
import ./checked.bend as Ck

def Note.at(+n: Nat, +a: Nat, +ws: P.Wds()) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.flat{ws, 0n}
    case 1n+(+p):
      Nt.Wd.flat{Con{Nt.Wd.adr{a}, ws}, 1n+p}

def Note.wd(w: Nt.Wd, +a: Nat) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Note.at(n, a, ws)
    case w0:
      w0

# the address a before a jump
def Note(r: Nt.Res, +a: Nat) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Note.wd(w, a), s}
    case r0:
      r0

def Log(t: Nt.Cell, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  match t:
    case Nt.Cell.frame{}:
      Note(r, Ck.Adr(w, 0n))
    case _:
      r

# the functions of the runtime that a block may call: Us of Targets/shared/roles/proofs/any/fine.bend. None makes a frame
def Helpers() -> List<&2, Nat>:
  [19n, 1n, 2n, 3n, 18n, 20n, 40n, 41n, 69n, 70n, 71n, 72n, 73n, 74n, 75n, 76n, 77n, 78n, 79n, 80n, 81n, 82n, 83n, 84n, 85n, 86n, 87n, 88n, 89n, 90n, 91n, 96n, 99n, 100n, 102n, 104n, 105n, 106n, 107n, 108n, 109n, 110n]

def Mark.at(+n: Nat, +ws: P.Wds()) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.flat{ws, 0n}
    case 1n+(+p):
      Nt.Wd.flat{Con{Nt.Wd.rfl{}, ws}, 1n+p}

def Mark.wd(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Mark.at(n, ws)
    case w0:
      w0

# a jump after the call of another function
def Mark(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Mark.wd(w), s}
    case r0:
      r0

# r, after a call of the function u
def Guard(u: Nat, +r: Nt.Res) -> Nt.Res:
  Bool.pick(Nt.Res, Ck.Among(Helpers(), u), r, Mark(r))

def Logs(as: List<&2, Nat>, +r: Nt.Res) -> Nt.Res:
  match as:
    case Nil{}:
      r
    case Con{+a, rest}:
      Note(Logs(rest, r), a)

'''+run.rstrip()+'''

# Without the addresses
# ---------------------

def Strip.ws(ws: P.Wds()) -> P.Wds():
  match ws:
    case Con{Nt.Wd.adr{_}, rest}:
      Strip.ws(rest)
    case Con{Nt.Wd.rfl{}, rest}:
      Strip.ws(rest)
    case ws0:
      ws0

def Strip.at(+n: Nat, +ws: P.Wds()) -> P.Wds():
  match n:
    case 0n:
      ws
    case 1n+_:
      Strip.ws(ws)

def Strip.wd(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Nt.Wd.flat{Strip.at(n, ws), n}
    case w0:
      w0

def Strip(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Strip.wd(w), s}
    case r0:
      r0

def strip.at(n: Nat, +a: Nat, +ws: P.Wds()) -> {Strip.wd(Note.at(n, a, ws)) == Nt.Wd.flat{Strip.at(n, ws), n} : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def strip.wd(w: Nt.Wd, +a: Nat) -> {Strip.wd(Note.wd(w, a)) == Strip.wd(w) : Nt.Wd}:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      strip.at(n, a, ws)
'''+''.join(f'    case Nt.Wd.{w}:\n      {{==}}\n' for w in W)+'''
def strip.note(r: Nt.Res, +a: Nat) -> {Strip(Note(r, a)) == Strip(r) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      Equal.cong(Nt.Wd, Nt.Res, v => Nt.Res.ret{v, s}, Strip.wd(Note.wd(w, a)), Strip.wd(w), strip.wd(w, a))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def strip.mark.at(n: Nat, +ws: P.Wds()) -> {Strip.wd(Mark.at(n, ws)) == Nt.Wd.flat{Strip.at(n, ws), n} : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def strip.mark.wd(w: Nt.Wd) -> {Strip.wd(Mark.wd(w)) == Strip.wd(w) : Nt.Wd}:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      strip.mark.at(n, ws)
'''+''.join(f'    case Nt.Wd.{w}:\n      {{==}}\n' for w in W)+'''
def strip.mark(r: Nt.Res) -> {Strip(Mark(r)) == Strip(r) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      Equal.cong(Nt.Wd, Nt.Res, v => Nt.Res.ret{v, s}, Strip.wd(Mark.wd(w)), Strip.wd(w), strip.mark.wd(w))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def strip.if(b: Bool, +r: Nt.Res) -> {Strip(Bool.pick(Nt.Res, b, r, Mark(r))) == Strip(r) : Nt.Res}:
  match b:
    case True{}:
      {==}
    case False{}:
      strip.mark(r)

def strip.guard(+u: Nat, +r: Nt.Res) -> {Strip(Guard(u, r)) == Strip(r) : Nt.Res}:
  strip.if(Ck.Among(Helpers(), u), r)

def strip.log(t: Nt.Cell, +w: Nt.Wd, +r: Nt.Res) -> {Strip(Log(t, w, r)) == Strip(r) : Nt.Res}:
  match t:
CELLS
def strip.logs(as: List<&2, Nat>, +r: Nt.Res) -> {Strip(Logs(as, r)) == Strip(r) : Nt.Res}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nt.Res, Strip(Note(Logs(rest, r), a)), Strip(Logs(rest, r)), Strip(r), strip.note(Logs(rest, r), a), strip.logs(rest, r))

def Ends(-fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Strip(r) : Nt.Res}

'''+two.rstrip()+'''

# FACT: without the addresses this is the run up to its first jump
'''+last.rstrip()+'''

# FACT: a helper leaves no mark
def guard.yes(+u: Nat, +r: Nt.Res, e: {Ck.Among(Helpers(), u) == True{} : Bool}) -> {Guard(u, r) == r : Nt.Res}:
  %Equal.sym(Bool, Ck.Among(Helpers(), u), True{}, e) : {Bool.pick(Nt.Res, _, r, Mark(r)) == r : Nt.Res}
  {==}

# The whole run
# -------------

def Last(r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  Leg.Last(Strip(r), fs)

def last(+n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> {Nt.Ins.run(n, c, ls, s, fs) == Last(run(n, c, ls, s, fs), fs) : Nt.Res}:
  %strip(n, c, ls, s, fs) : {Nt.Ins.run(n, c, ls, s, fs) == Leg.Last(_, fs) : Nt.Res}
  Leg.last(n, c, ls, s, fs)
'''
t=open('src/Compiler/Native/impl.bend').read(); k=t.index('type Cell is'); cs=re.findall(r'^  (Cell\.\w+)\{(.*?)\}',t[k:t.index('\n\n',k)],re.M); assert len(cs)>3
out=out.replace('CELLS',''.join(f'    case Nt.{c}{{{", ".join("_" for a in re.findall(r"\w+:", f))}}}:\n      '+('strip.note(r, Ck.Adr(w, 0n))' if c=='Cell.frame' else '{==}')+'\n' for c,f in cs))
open('src/Compiler/Native/proofs/logged.bend','w').write(out)
