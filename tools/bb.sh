#!/bin/bash
# usage: bash tools/bb.sh <id> <Module>   (submit + wait up to 170s)
#        bash tools/bb.sh <id>            (wait only)
cd "$HOME/mnt/Li Yau Lean"
id=$1; tgt=$2
[ -n "$tgt" ] && echo "$id $tgt" > build.request
for i in $(seq 1 170); do grep -q "^$id " build.status 2>/dev/null && break; sleep 1; done
if grep -q "^$id " build.status; then
  cat build.status
  grep -v '^⣿\|^✔\|^⡿\|^⣟\|^⣯\|^⣷\|^⣾\|^⣽\|^⣻\|^⢿' build.log | grep -E '^error|declaration uses' -A${3:-14} | grep -v "^inst✝\|: Type u_\|^X : Type" | head -${4:-90}
else echo "RUNNING"; fi
