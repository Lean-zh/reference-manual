#!/usr/bin/env bash
set -euo pipefail

# Generate the manual and tutorials with support for preview and production modes

# Default values
MODE="preview"
VERSION=""
OUTPUT="_out/site"
DRAFT_FLAG=""

# Parse arguments
while [[ $# -gt 0 ]]; do
  case $1 in
    --mode)
      MODE="$2"
      shift 2
      ;;
    --version)
      VERSION="$2"
      shift 2
      ;;
    --output)
      OUTPUT="$2"
      shift 2
      ;;
    --draft)
      DRAFT_FLAG="--draft"
      shift
      ;;
    *)
      echo "Unknown option: $1"
      echo "Usage: $0 [--mode preview|production] [--version VERSION] [--output DIR] [--draft]"
      exit 1
      ;;
  esac
done

# Validate production mode requirements
if [ "$MODE" = "production" ]; then
  if [ -z "$VERSION" ]; then
    echo "Error: --version required for production mode"
    exit 1
  fi
  if [ -n "$DRAFT_FLAG" ]; then
    echo "Error: --draft not supported in production mode"
    exit 1
  fi
fi

# Set up remote configs based on mode
if [ "$MODE" = "preview" ]; then
  REF_REMOTE_CONFIG="test-data/reference-remotes.json"
  TUT_REMOTE_CONFIG="test-data/tutorial-remotes.json"
else
  # Production mode: generate temporary configs outside the project's build
  # directories.  The documentation executables clear their own temporary
  # build output before reading the remote config, so putting these files in
  # `_build` makes them disappear between argument parsing and rendering.
  CONFIG_TMPDIR="${RUNNER_TEMP:-${TMPDIR:-/tmp}}"
  mkdir -p "$CONFIG_TMPDIR"
  REF_REMOTE_CONFIG="$CONFIG_TMPDIR/reference-manual-production-remotes-reference.json"
  TUT_REMOTE_CONFIG="$CONFIG_TMPDIR/reference-manual-production-remotes-tutorials.json"

  # Replace __VERSION__ in templates and write to temporary files.
  sed "s/__VERSION__/$VERSION/g" config/production-remotes-reference.json.template > "$REF_REMOTE_CONFIG"
  sed "s/__VERSION__/$VERSION/g" config/production-remotes-tutorials.json.template > "$TUT_REMOTE_CONFIG"

  echo "Generated production configs with version $VERSION"
fi

# Set up output locations based on draft mode
if [ -n "$DRAFT_FLAG" ]; then
  MANUAL_FLAGS=(--output _out/draft "$DRAFT_FLAG")
  REF_SOURCE="_out/draft/html-multi"
else
  MANUAL_FLAGS=()
  REF_SOURCE="_out/html-multi"
fi

# Generate the manual and tutorials. The expansion of MANUAL_FLAGS also works
# when the array is empty and bash is older than 4.4.
echo "Running generate-manual with args --depth 2 --verbose --delay-html-multi multi.json --remote-config $REF_REMOTE_CONFIG --with-word-count words.txt ${MANUAL_FLAGS[*]-}"
lake --quiet exe generate-manual --depth 2 --verbose --delay-html-multi multi.json --remote-config "$REF_REMOTE_CONFIG" --with-word-count "words.txt" ${MANUAL_FLAGS[@]+"${MANUAL_FLAGS[@]}"}

echo "Running generate-tutorials with args --verbose --delay tutorials.json --remote-config $TUT_REMOTE_CONFIG"
lake --quiet exe generate-tutorials --verbose --delay tutorials.json --remote-config "$TUT_REMOTE_CONFIG"

python3 scripts/fix-tutorial-root-links.py tutorials.json _tutorial-out/xref.json

echo "Running generate-manual with args --verbose --resume-html-multi multi.json --remote-config $REF_REMOTE_CONFIG ${MANUAL_FLAGS[*]-}"
lake --quiet exe generate-manual --verbose --resume-html-multi multi.json --remote-config "$REF_REMOTE_CONFIG" ${MANUAL_FLAGS[@]+"${MANUAL_FLAGS[@]}"}

echo "Running generate-tutorials with args --verbose --resume tutorials.json --remote-config $TUT_REMOTE_CONFIG"
lake --quiet exe generate-tutorials --verbose --resume tutorials.json --remote-config "$TUT_REMOTE_CONFIG"

python3 scripts/fix-tutorial-root-links.py tutorials.json _tutorial-out/xref.json _tutorial-out

# Localize generated browser tooltips on translated reference pages without
# changing the hover payloads used by untranslated chapters.
python3 scripts/localize-generated-html.py "$REF_SOURCE"

# v4.20.1 is an upstream orphan source module: it is not imported by the
# Release Notes aggregate and has no route in the official generated manual.
# The generator nevertheless discovers its olean when a full build was run.
# Keep the published route set identical to the aggregate/manual route set.
rm -rf "$REF_SOURCE/releases/v4.20.1"

# Set up output directories
echo "Setting up output directories"
mkdir -p "$OUTPUT/reference"
mkdir -p "$OUTPUT/tutorials"

# Copy files
echo "Copying files to site directory"
if [ "$MODE" = "preview" ]; then
  cp test-data/index.html "$OUTPUT/index.html"
fi
cp -r "$REF_SOURCE"/* "$OUTPUT/reference/"
cp -r _tutorial-out/* "$OUTPUT/tutorials/"

echo "Done! Site generated at $OUTPUT/"
