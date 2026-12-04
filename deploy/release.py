#!/usr/bin/env python3
import argparse
import datetime
import html
import json
import os
import re
import shutil
import tempfile
from pathlib import Path
from urllib.parse import quote

from release_utils import (
    compare_versions,
    find_latest_version,
    parse_version,
    run_git_command,
)


def publish_latest_links(version_dir, latest_dir):
    """Keep the latest page URLs and public exports available beside the versioned site."""
    for source in version_dir.rglob("*"):
        if not source.is_file():
            continue

        destination = latest_dir / source.relative_to(version_dir)
        if source.suffix.lower() in (".html", ".htm"):
            target = source.parent if source.name == "index.html" else source
            url = quote(os.path.relpath(target, destination.parent))
            if source.name == "index.html":
                url += "/"

            escaped_url = html.escape(url, quote=True)
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(
                f"""<!doctype html>
<html lang="zh-CN">
<meta charset="utf-8">
<title>Lean 语言参考手册</title>
<meta http-equiv="refresh" content="0; url={escaped_url}">
<script>location.replace({json.dumps(url)} + location.search + location.hash);</script>
<a href="{escaped_url}">阅读 Lean 语言参考手册</a>
</html>
""",
                encoding="utf-8",
            )
        elif (
            source.name in ("xref.json", "-verso-docs.json") or source.suffix == ".zip"
        ):
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)


def deploy_version(source_dir, version, commit_sha, branch):
    """Publish one manual version while retaining past deployments in Git history."""
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?", version):
        raise ValueError(f"Invalid Lean release version: {version}")
    if not (source_dir / "index.html").is_file():
        raise ValueError(f"Missing generated index.html in {source_dir}")

    landing_page = Path(__file__).with_name("index.html")
    with tempfile.TemporaryDirectory() as temp_dir:
        site = Path(temp_dir) / "site"
        remote_branch = f"origin/{branch}"
        run_git_command(
            ["git", "worktree", "add", "--detach", str(site), remote_branch]
        )
        git = ["git", "-C", str(site)]
        try:
            previous = find_latest_version(site)
            if (
                previous
                and compare_versions(parse_version(version), parse_version(previous))
                == -1
            ):
                raise ValueError(
                    f"Cannot replace Lean {previous} with the older version {version}"
                )

            # This worktree contains the generated deployment branch. Keep other
            # root files such as any Pages domain configuration.
            for path in site.iterdir():
                if (
                    path.name not in ("latest", "stable")
                    and parse_version(path.name) is None
                ):
                    continue
                if path.is_dir() and not path.is_symlink():
                    shutil.rmtree(path)
                else:
                    path.unlink()

            version_dir = site / version
            shutil.copytree(source_dir, version_dir)
            timestamp = datetime.datetime.now(datetime.timezone.utc).strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            )
            stamp = f"<!-- Generated from commit {commit_sha} at {timestamp} -->\n"
            for page in version_dir.rglob("*"):
                if page.is_file() and page.suffix.lower() in (".html", ".htm"):
                    page.write_text(
                        stamp + page.read_text(encoding="utf-8"), encoding="utf-8"
                    )

            publish_latest_links(version_dir, site / "latest")
            shutil.copyfile(landing_page, site / "index.html")
            (site / ".nojekyll").touch()

            run_git_command([*git, "add", "--all"])
            if run_git_command([*git, "status", "--porcelain"]):
                run_git_command(
                    [
                        *git,
                        "commit",
                        "-m",
                        f"Deploy Lean {version} as the latest manual",
                    ]
                )
            deployed_commit = run_git_command([*git, "rev-parse", "HEAD"])
            run_git_command(["git", "branch", "--force", branch, deployed_commit])
        finally:
            run_git_command(["git", "worktree", "remove", "--force", str(site)])


def main():
    parser = argparse.ArgumentParser(
        description="Publish the latest build of the Chinese Lean manual"
    )
    parser.add_argument(
        "source_dir", type=Path, help="Generated site, such as html/site/reference"
    )
    parser.add_argument("version", help="Lean release version used to build the site")
    parser.add_argument(
        "commit_sha", help="Full SHA of the source commit being deployed"
    )
    parser.add_argument("branch", help="Git branch for the generated site")
    args = parser.parse_args()
    deploy_version(args.source_dir, args.version, args.commit_sha, args.branch)


if __name__ == "__main__":
    main()
