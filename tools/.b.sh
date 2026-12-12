cd "$HOME/mnt/Li Yau Lean"
id=$1; tgt=$2
echo "$id $tgt" > build.request
for i in $(seq 1 170); do grep -q "^$id " build.status 2>/dev/null && break; sleep 1; done
cat build.status
grep -v '^⣿\|^✔\|^⡿\|^⣟\|^⣯\|^⣷\|^⣾\|^⣽\|^⣻\|^⢿' build.log | grep -E 'error|warning: declaration uses|^== exit' -A6 | head -${3:-150}
