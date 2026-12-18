#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# Start the workflows behind the required checks of `main` (and the release bundle workflow) on a
# pull request's branch.
#
# Usage: scripts/ci/start_pr_checks.sh <branch> <pr-number>
#
# The bot workflows (toolchain, cargo, CBMC, Charon and Z3 updates, release PRs) open their pull
# requests with the default `GITHUB_TOKEN`. Events created with that token don't start workflow
# runs, except `workflow_dispatch` and `repository_dispatch`, so these pull requests get no CI. This
# script dispatches each workflow on the pull request's branch: the runs check out the branch head,
# which is the pull request's head commit, so their check runs (`regression (ubuntu-22.04)`,
# `format-check`, `Auto Label`, ...) count for the pull request.
#
# It needs `GH_TOKEN` with `actions: write`. A maintainer can also run it by hand. If it fails,
# close and reopen the pull request: that starts the `pull_request` workflows too.

set -eu

if [[ $# -ne 2 ]]; then
  echo "usage: $0 <branch> <pr-number>" >&2
  exit 1
fi
branch=$1
pr_number=$2
# The repository the workflow runs in, or Kani's when run by hand.
repo=${GITHUB_REPOSITORY:-model-checking/kani}

# The workflows that report the required checks of `main`:
# - kani.yml: regression (ubuntu-22.04), perf, documentation
# - format-check.yml: format-check, clippy-check
# - deny.yml: audit
# - extra_jobs.yml: Auto Label (it needs the pull request number)
# and release.yml, which is not required but builds and tests the release bundles
# (TestLocalToolchain, TestBundle), which matters most for toolchain and release PRs. Its release
# job only runs on a `kani-*` tag.
workflows=(kani.yml format-check.yml deny.yml release.yml)

# Start every workflow even if one fails, then fail if any did.
failed=()
for workflow in "${workflows[@]}"; do
  echo "Start ${workflow} on ${branch}"
  gh workflow run "${workflow}" --repo "${repo}" --ref "${branch}" || failed+=("${workflow}")
done
echo "Start extra_jobs.yml on ${branch} for #${pr_number}"
gh workflow run extra_jobs.yml --repo "${repo}" --ref "${branch}" -f pr-number="${pr_number}" \
  || failed+=(extra_jobs.yml)

if [[ ${#failed[@]} -ne 0 ]]; then
  echo "error: could not start ${failed[*]} on ${branch}; close and reopen #${pr_number} to run CI" >&2
  exit 1
fi
