#!/bin/bash
# what a join changed: law lines, protected files, holes. usage: sup-join.sh FROM [TO]
A=$1; B=${2:-merge/main-line}
git log --oneline --no-merges $A..$B; git diff --stat $A $B | tail -1
echo "law lines: $(git diff $A $B -- '*.bend' '*.lean' | grep -cE '^[-+](law |  for |  exs |theorem )')"
echo "spec or model files: $(git diff --name-only $A $B | grep -E '(spec|contract)\.bend$|/Model/|^frozen/|\.lean$' | tr '\n' ' ')"
echo "protected: $(git diff --name-only e1acaabf $B -- bend src/solver_contract src/Book/impl.bend 'src/Book/*.lean' src/Book/Generated src/Book/scripts src/Shared/DataForm.lean | tr '\n' ' ')"
echo "holes: $(git diff $A $B | grep -cE '^\+.*(sorry|axiom |admit)')"
echo "gates: $(git diff --name-only $A $B | grep -E 'cost\.ts|trades\.txt|real\.ts|tests/|bench/|\.github' | tr '\n' ' ')"
