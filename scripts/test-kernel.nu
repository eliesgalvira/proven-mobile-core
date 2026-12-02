#!/usr/bin/env nu
# Runs kernel/tests/*.bend, or only the named ones (`pdu_session` or
# `kernel/tests/pdu_session.bend`, each once however it is named), --jobs at
# a time. Each must build, exit 0, print no FAIL line and print a line
# starting PASS or SKIP. With --strict, SKIP fails too. Tests are compiled to
# a binary first: `bend file.bend` overflows the machine stack on
# million-element lists where the binary does not (Bend WONTFIX, #798). Each
# run builds under its own name and then renames it to
# build/kernel-tests/<stem>, so two runs never execute each other's binary.
# The limits only end a hung phase: the largest tests build in about 135 s on
# an idle core and several times that on a loaded machine.

const BUILD_LIMIT = 1200
const RUN_LIMIT = 300

def phase [name: string, limit: int, r: record]: nothing -> list<string> {
  if $r.exit_code == 124 { [$"($name) timed out after ($limit) s"] } else if $r.exit_code != 0 { [$"($name) failed \(exit ($r.exit_code)\)"] } else { [] }
}

def one [file: string, bin: string, strict: bool]: nothing -> record {
  let stem = $file | path parse | get stem
  let exe = $bin | path join $"($stem).(random chars --length 12)"
  let built = do { ^timeout $BUILD_LIMIT bend $file -o $exe } | complete
  let ran = if $built.exit_code == 0 { do { ^timeout $RUN_LIMIT $exe } | complete } else { {exit_code: 0, stdout: "", stderr: ""} }
  if ($exe | path exists) { mv -f $exe ($bin | path join $stem) }
  let out = ($ran.stdout | lines) ++ ($ran.stderr | lines)
  let shown = if $built.exit_code == 0 { $out } else { ($built.stdout | lines) ++ ($built.stderr | lines) }
  let errors = (phase build $BUILD_LIMIT $built) ++ (phase run $RUN_LIMIT $ran) ++ (
    if ($built.exit_code != 0) or ($ran.exit_code != 0) { [] }
    else if ($out | any {|l| $l starts-with FAIL }) { ["a check failed"] }
    else if not ($out | any {|l| ($l starts-with PASS) or ($l starts-with SKIP) }) { ["no PASS or SKIP line"] }
    else if $strict and ($out | any {|l| $l starts-with SKIP }) { ["SKIPPED tests are not allowed with --strict"] }
    else { [] })
  {file: $file, lines: ($shown ++ ($errors | each {|e| $"FAILED: ($e)" })), ok: ($errors | is-empty)}
}

def main [--strict, --jobs: int = 6, ...tests: string] {
  cd ($env.FILE_PWD | path dirname)
  if $jobs < 1 { error make {msg: $"--jobs must be at least 1, got ($jobs)"} }
  let files = if ($tests | is-empty) {
    glob --no-dir kernel/tests/*.bend | each {|f| $f | path relative-to (pwd) } | sort
  } else {
    $tests | each {|t| $"kernel/tests/($t | path parse | get stem).bend" } | uniq
  }
  let missing = $files | where {|f| not ($f | path exists) }
  if ($missing | is-not-empty) { error make {msg: $"no such test: ($missing | str join ', ')"} }
  if ($files | is-empty) { error make {msg: "no tests to run"} }
  let bin = "build/kernel-tests"
  mkdir $bin
  let results = $files | par-each --keep-order --threads $jobs {|f| one $f $bin $strict }
  $results | each {|r| $r.lines | each {|l| print $"($r.file): ($l)" } } | ignore
  let failed = $results | where not ok | get file
  if ($failed | is-not-empty) {
    print $"failed: ($failed | str join ', ')"
    exit 1
  }
}
