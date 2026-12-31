M=REPOS/bend-bootstrap/.cache/merge; cd "$(cat $M/t4-path)"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"; ls -d node_modules >/dev/null && bun run typecheck 2>&1 | tail -20; exit ${PIPESTATUS[0]}
