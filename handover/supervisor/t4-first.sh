source REPOS/bend-bootstrap/.cache/merge/t4-clean.sh "$1"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
set +e
/usr/bin/time -f 'lake build %e s peak %M KiB' lake build 2>&1 | grep -vE '^. \[[0-9]+/[0-9]+\] (Built|Replayed)' ; echo "lake build exit ${PIPESTATUS[0]}"
lake lean src/Joining/scripts/Statements.lean; echo "Statements exit $?"
/usr/bin/time -f 'milestones %e s peak %M KiB' opam exec --switch=wasm-spec -- bun tools/milestones.ts "$run/work"; echo "milestones exit $?"
ls -la "$run/work"
