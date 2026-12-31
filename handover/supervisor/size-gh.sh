# size-gh.sh RUN: one line for each job of a run of the workflow memory
R=MattCozendey/bend-bootstrap
gh run view -R $R $1 --json jobs --jq '.jobs[]|"\(.databaseId) \(.status) \(.conclusion) \(.name)"' | while read j s c n; do
  if [ "$s" = completed ]; then echo "$n [$c] $(gh api repos/$R/actions/jobs/$j/logs 2>/dev/null | grep -aE "Z src/main.bend U|Z closed|Z Error|out of memory|whole.bendtt$|elapsed" | grep -av "##\[\|36;1m" | cut -c30-330 | tr '\n' ' ')"; else echo "$n [$s]"; fi; done
