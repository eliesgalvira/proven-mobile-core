# Blockers

One entry per blocker: ticket, what was tried, smallest reproduction, what would unblock it.

## The edge ends on a step that answers with more than 65535 actions, and one NGAP association going down can make one (needs-human)

- **What:** the Actions frame counts its actions in 16 bits (`docs/spec/milestone-1.md` § The frame protocol). Every step that gives up the UE contexts of one association answers for all of them in one frame: the association going down, and its NG Setup again (`R.Route.reset`). `F.Actions.make` takes the count from the list and `B.write_u16` writes its low 16 bits, so from 65536 actions on the count is short of the list. The edge then reads fewer actions than the body holds, refuses the frame whole and ends, running none of them; every other association and the UPF's go with it.
- **Where it starts:** `amf.reset.bounded` gives at most one action, two for each context and three for each session the state holds, so a state of U contexts and S sessions with 2U + 3S ≤ 65534 is never affected. By the steps `kernel/tests/reset_size.bend` runs, each action the step returns being one of the frame's (`N.Act.render`):

  | The step | Actions | The first that does not fit |
  |---|---|---|
  | the gNB of registered UEs goes down, or sends NG Setup again | 2 per session, 30 octets: its Session Deletion Request and its guard | 32768th session |
  | the target of N2 handovers does, not yet acknowledged | 2 per UE (4483 for 2241 UEs) | 32768th UE |
  | the source of N2 handovers does, not yet acknowledged | 1 per UE (2242 for 2241 UEs) and 2 per session | 21845th UE, with one session each |

  The 2 per session is read off the 30 octets a session takes, not counted; no step was run at these sizes.
- **Was:** the edge took an Actions frame of at most 262144 octets, so the limit was the 8736th session. It reads any length now (`loop/decisions.md`), which leaves this one.
- **Reproduction:** in the edge, `frame::parse_actions(&frame::actions_body(&vec![Action::TimerCancel(1); 65_536]))` is `Err(Trailing)` (`edge/tests/frames.rs`). In the kernel by reading alone: `F.Actions.valid` asks that the count fit 16 bits, and nothing asks it of what `Kernel.frames` returns.
- **Not affected:** what an association with the UPF leaves behind goes one session per step (`smf.upf.sessions_lost`), and every other step answers for one UE, its relayed octets checked against the frame (`amf.relay.fits`).
- **Why not in the kernel:** `amf.assoc_down.releases_all` says that after the step no context is owned by the association. Giving them up over several steps, as the UPF's sessions are, would need that law weakened and contexts kept whose gNB is gone.
- **What would unblock it:** the frame's specification, which is the owner's (`docs/spec/milestone-1.md`, `test-vectors/frames.json`, `frame.actions.roundtrip`): settle the Actions length rule (the spec still says 262144 octets both ways, where the edge now lifts it for kernel answers) together with either a 32-bit action count or a step's answer split across several Actions frames, the last one marked, run in order as one.
