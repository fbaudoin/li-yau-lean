#!/bin/bash
# Build server for the Li-Yau Lean project.
# Start once (from Terminal):  caffeinate -i bash ~/Documents/"Li Yau Lean"/tools/build-server.sh
# It watches for a file "build.request" in the project folder, containing
#   "<id> setup"           -> fetch Mathlib toolchain, lake update, lake exe cache get
#   "<id> <Module.Name>"   -> lake build <Module.Name>
# and writes the output to build.log and "<id> <exit code>" to build.status.
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"
echo "$(date '+%F %T') server started, pid $$, dir $(pwd)" >> server.log
echo "Build server running in $(pwd). Leave this window open (Ctrl-C to stop)."
while true; do
  if [ -f build.request ]; then
    req=$(head -c 300 build.request | tr -cd 'A-Za-z0-9_. \n' | head -1)
    rm -f build.request
    id=$(echo "$req" | awk '{print $1}')
    tgt=$(echo "$req" | awk '{print $2}')
    echo "$(date '+%F %T') request $id: $tgt" >> server.log
    {
      echo "== request $id: $tgt  ($(date '+%F %T'))"
      if [ "$tgt" = "setup" ]; then
        curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain && cat lean-toolchain &&
        lake update && lake exe cache get
      elif [ -n "$tgt" ]; then
        lake build "$tgt"
      else
        false
      fi
    } > build.out 2>&1
    code=$?
    echo "== exit $code ($(date '+%F %T'))" >> build.out
    mv -f build.out build.log
    echo "$id $code" > build.status
    echo "$(date '+%F %T') done $id exit $code" >> server.log
  fi
  sleep 3
done
