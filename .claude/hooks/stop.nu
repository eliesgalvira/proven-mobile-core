# Keeps a cloud loop session working while eligible tickets remain (AGENTS.md § The implementation loop).

const STATE = "/tmp/loop-stop-guard"

def main [] {
  if $env.CLAUDE_CODE_REMOTE? != "true" { return }
  let project = $env.CLAUDE_PROJECT_DIR? | default ""
  if ($project | is-empty) or ($project | path type) != dir { return }
  cd $project
  if ("loop/progress.md" | path type) != file { return }

  ^git fetch -q origin | complete
  if (^git rev-parse -q --verify refs/remotes/origin/loop/stop | complete).exit_code == 0 { return }
  if (open --raw loop/progress.md) !~ '(?m)^\| [0-9]+ \|[^|]*\| (todo|in-progress) \|' { return }

  let head = ^git rev-parse HEAD | str trim
  let saved = try {
    let fields = open --raw $STATE | str trim | split row -r '\s+'
    {head: $fields.0, count: ($fields.1 | into int)}
  } catch { {head: "", count: 0} }
  let count = if $saved.head == $head { $saved.count + 1 } else { 1 }
  $"($head) ($count)\n" | save --force $STATE
  if $count > 3 { return }

  print ({decision: "block", reason: "Tickets remain in loop/progress.md. Follow AGENTS.md § The implementation loop: commit and push what you have, then take the next eligible ticket. If every remaining ticket is blocked by a blocked or needs-human ticket, mark them so in loop/progress.md, push, and stop."} | to json --raw)
}
