#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

upstream_url=https://github.com/leanprover/reference-manual
upstream_ref=refs/remotes/upstream-tracker/main
baseline=$(cat config/upstream-baseline)

if [[ ! "$baseline" =~ ^[0-9a-f]{40}$ ]]; then
    echo 'config/upstream-baseline must contain a full upstream commit SHA.' >&2
    exit 1
fi

git fetch --no-tags "$upstream_url.git" "+refs/heads/main:$upstream_ref"
upstream=$(git rev-parse "$upstream_ref")
if ! git merge-base --is-ancestor "$baseline" "$upstream"; then
    echo 'The recorded baseline is no longer in upstream main history.' >&2
    exit 1
fi

pending=$(git rev-list --count "$baseline..$upstream")
local_toolchain=$(cat lean-toolchain)
upstream_toolchain=$(git show "$upstream:lean-toolchain")

printf '## Lean 手册上游更新\n\n'
printf -- "- 翻译基线 [\`%s\`](%s/commit/%s)，本仓库工具链 \`%s\`\n" \
    "${baseline:0:12}" "$upstream_url" "$baseline" "$local_toolchain"
printf -- "- 上游 \`main\` [\`%s\`](%s/commit/%s)，上游工具链 \`%s\`\n" \
    "${upstream:0:12}" "$upstream_url" "$upstream" "$upstream_toolchain"

if [[ "$pending" == 0 ]]; then
    printf -- '- 基线已追平上游。\n'
    exit 0
fi

printf -- '- 待同步 %s 个提交。[查看完整差异](%s/compare/%s...%s)\n' \
    "$pending" "$upstream_url" "$baseline" "$upstream"

printf "\n### 待同步提交\n\n\`\`\`text\n"
git --no-pager log --topo-order --reverse --format='%h %s' "$baseline..$upstream"
printf "\`\`\`\n\n### 改动文件\n\n\`\`\`text\n"
git --no-pager diff --name-status "$baseline" "$upstream"
printf "\`\`\`\n"
