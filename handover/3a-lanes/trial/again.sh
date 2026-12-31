cd REPOS/bb-merge/3a-lanes && pwsh -NoProfile -File .cache/merge/go.ps1 -Name lanesbuild1 -Command 'bash .cache/merge/buildg.sh' -Mode Light -Tail 12 && bun .cache/lanes/make.ts
