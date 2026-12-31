# what the mktalks scripts share
B0='WORKTREE/src/Targets/Pair/proofs/link/'
IT='Maybe<&2, Bo.Item>'; OP='Maybe<&2, Ro.Open>'; OF='Maybe<&2, Pa.Offer>'
F8=['got','sent','lent','wait','open','work','rest','asked']
def T8(**k): return 'Ro.Talk{'+', '.join(k.get(f,f) for f in F8)+'}'
def P8(): return 'Ro.Talk{'+', '.join('+'+f for f in F8)+'}'
HE='Maybe<&2, Ro.Heard>'
