#!/bin/bash
# commit.sh "message": sync scripts, commit, push
cd WORKTREE; A=SCRATCH
$A/sync.sh >/dev/null 2>&1; cp $A/gen/*.sh handover/scripts/gen/ 2>/dev/null; sed -i "s|$A|SCRATCH|g; s|WORKTREE|WORKTREE|g" handover/scripts/gen/*.sh
git add -A; git commit -qm "$1

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01S71dGoQUGWmGKx47mZyDXP" && git push -q origin wip/packet; git log --oneline | head -1; git status --short | head -3
