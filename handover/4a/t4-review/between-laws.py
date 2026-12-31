import sys; repo=sys.argv[1]
from order import g,affected
A,B=g['A'],g['B']; P=('src/Solver/Program/compact.bend','Unpack.part'); L=('src/Solver/Program/proofs/main.bend',)
for k in ('law_seals','law_part'):
    a=affected(A,L+(k,),[P]); print(k,len(a)); [print('  ',i[0].split('src/')[1],i[1]) for i in a]
