# mkleft.py: writes left.bend out of fresh.bend: what else no step of a row changes
R='WORKTREE/src/Targets/Pair/proofs/link/'
t=open(R+'fresh.bend').read()
i=t.index('import Base'); t='''# What no step of a row or of a message changes
# =============================================
#
# Written by mkleft.py out of fresh.bend. No body goes: that is only when a block is dropped. The request stays, too.

'''+t[i:]
a='def Same(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:\n'
i=t.index(a); j=t.index('\n\n',i)
t=t[:i]+'''type Left is Data:
  Left{main: Bool, cap: Nat, slots: U32, ask: Maybe<&2, L.Body>, asked: L.Us(), gone: L.Us()}

def left(l: L.Link) -> Left:
  match l:
    case L.Link{main, cap, slots, _, _, _, _, _, _, _, ask, asked, _, gone}:
      Left{main, cap, slots, ask, asked, gone}

'''+a+'  {left(m) == left(l) : Left}'+t[j:]
i=t.index('def then('); j=t.index('\n\n',i)
s=t[i:j]; k=s.index('\n'); t=t[:i]+s[:k+1]+'  Equal.trans(Left, left(n), left(m), left(l), b, a)'+t[j:]
i=t.index('def set('); j=t.index('\n\n',i); t=t[:i]+t[i:j].replace('\n      e','\n      {==}')+t[j:]
open(R+'left.bend','w').write(t)
