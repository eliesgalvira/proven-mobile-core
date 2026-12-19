# Installs .githooks in every session (AGENTS.md § Publishing). Provisions Bend and Lean
# in cloud sessions from GitHub release assets, which the default network level allows. Local
# machines install their own toolchain.

const BEND_VERSION = "2.0.39"
const BEND_SHA256 = "6cf462fd8f70b094a4950ebb709a9c4ffd8f1d1189d9cedf1fd63cd5d041c7ab"
const LEAN_VERSION = "4.34.0"
const LEAN_SHA256 = "caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b"
const BEND_HOME = "/opt/bend"

# The command's output and errors, or "" when it is not installed.
def --wrapped output [...cmd: string]: nothing -> string {
  try { run-external ...$cmd o+e>| complete | get stdout | str trim } catch { "" }
}

def first-line []: string -> string { lines | first 1 | str join }

def fetch [url: string, dest: path, sha256: string] {
  ^curl -fsSL --retry 3 --retry-all-errors -o $dest $url
  if (open --raw $dest | hash sha256) != $sha256 {
    error make --unspanned {msg: $"($dest | path basename): checksum mismatch"}
  }
}

def link [target: path, name: string] {
  ^ln -sf $target $"/usr/local/bin/($name)"
}

# The warm-up proof's run, once Bend and Lean are in place.
def provision [tmp: path]: nothing -> record {
  if not (output $"($BEND_HOME)/bin/bend" version | str contains $BEND_VERSION) {
    let name = $"bend-($BEND_VERSION)-linux-x64.tar.gz"
    fetch $"https://github.com/bendlang/bend/releases/download/v($BEND_VERSION)/($name)" ($tmp | path join $name) $BEND_SHA256
    ^tar -xzf ($tmp | path join $name) -C $tmp --no-same-owner --no-same-permissions
    rm -rf $BEND_HOME
    mkdir ($BEND_HOME | path join bin)
    for item in [bend2 guide] { mv ($tmp | path join bend $item) ($BEND_HOME | path join $item) }
    mv ($tmp | path join bend/bin/bend) ($BEND_HOME | path join bin/bend)
  }

  let lean_dir = $env.HOME | path join .elan/toolchains $"leanprover--lean4---v($LEAN_VERSION)"
  if not (output $"($lean_dir)/bin/lean" --version | str contains $"version ($LEAN_VERSION)") {
    if (which zstd | is-empty) {
      ^apt-get update -qq o> /dev/null
      ^apt-get install -y -qq zstd o> /dev/null
    }
    let name = $"lean-($LEAN_VERSION)-linux.tar.zst"
    fetch $"https://github.com/leanprover/lean4/releases/download/v($LEAN_VERSION)/($name)" ($tmp | path join $name) $LEAN_SHA256
    rm -rf $lean_dir
    mkdir $lean_dir
    ^tar --zstd -xf ($tmp | path join $name) -C $lean_dir --strip-components=1
  }

  link ($BEND_HOME | path join bin/bend) bend
  for name in [lean leanc lake] { link ($lean_dir | path join bin $name) $name }
  if ($env.CLAUDE_ENV_FILE? | is-not-empty) {
    $"export BEND_HOME=($BEND_HOME) BEND_NO_TELEMETRY=1\n" | save --append $env.CLAUDE_ENV_FILE
  }

  "import Base\n\nlaw warm:\n  {0n == 0n : Nat}\n" | save ($tmp | path join LAWS.bend)
  "import Base\nimport ./LAWS.bend as L\n\ndef L.warm():\n  {==}\n" | save ($tmp | path join PROOF.bend)
  cd $tmp
  ^bend PROOF.bend --verdict | complete
}

def main [] {
  let project = $env.CLAUDE_PROJECT_DIR? | default "."
  let githooks = $project | path join .githooks
  if ($githooks | path type) == dir {
    let hooks = output git -C $project rev-parse --path-format=absolute --git-path hooks
    mkdir $hooks
    for hook in (ls $githooks | get name) { cp $hook $hooks }
  }
  if $env.CLAUDE_CODE_REMOTE? != "true" { return }

  $env.BEND_HOME = $BEND_HOME
  $env.BEND_NO_TELEMETRY = "1"
  let tmp = mktemp -d
  let warm = try { provision $tmp } catch {|e| rm -rf $tmp; error make --unspanned {msg: $e.msg} }
  rm -rf $tmp
  print ($warm.stdout | lines | last 1 | str join)
  if $warm.exit_code != 0 { exit $warm.exit_code }

  print $"toolchain: (output bend version) | (output lean --version | first-line) | (output clang --version | first-line) | (output cargo --version)"
}
