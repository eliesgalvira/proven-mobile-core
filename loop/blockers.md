# Blockers

One entry per blocker: ticket, what was tried, smallest reproduction, what would unblock it.

## The edge ends on an Actions frame larger than 262144 octets, and one NGAP association going down can make one

- **What:** every step that gives up the UE contexts of one association answers for all of them in one Actions frame: the association going down, and its NG Setup again (`R.Route.reset`). The edge takes at most 262144 octets and ends on more, so every other association and the UPF's go with it.
- **Measured**, the Actions body for n UEs, each with its own identities, on this branch and on `main` (b0c74a9); the first that does not fit is the first UE, or session, that makes the frame too large:

  | The step | Octets on `main` | Octets here | Does not fit on `main` | Does not fit here |
  |---|---|---|---|---|
  | the gNB of registered UEs goes down, or sends NG Setup again | 30 per session | 30 per session | 8736th session | 8736th session |
  | the source of N2 handovers does, not yet acknowledged | 30 per UE and 30 per session | the same | 4299th UE, with one session each | the same |
  | the same, acknowledged | 63 per UE with one session | the same | 4162nd UE, with one session each | the same |
  | the target of N2 handovers does, not yet acknowledged | 118 per UE | 43 per UE | 2225th UE | 6104th UE |
  | the same, each UE owed the release of 14 sessions dropped meanwhile | 118 per UE, the releases never sent | 47 per UE, the releases sent in a step of each UE's own 2 ms later, 1021 octets | 2225th UE | 5585th UE |

  The 16-bit action count is never the first limit, and a renewal or a Path Switch in progress adds nothing. It takes as many real UEs on one gNB; no message of a gNB without them does it. So the limit was there on `main`, and nothing on this branch lowers it.
- **What a UE is owed is not in it:** for a time this branch sent each UE its owed releases in that step, 1037 octets each for 14, so the 253rd such UE made the frame too large: with 260 UEs taken there message by message it was 268881 octets, and is 11903 now. `amf.reset.bounded` says it cannot come back: the step sends no UE a protected NAS message, has at most two actions per context and three per session, and is the same octet by octet whatever the contexts are owed.
- **Not affected:** what an association with the UPF leaves behind goes one session per step (`smf.upf.sessions_lost`), and every other step answers for one UE, its relayed octets checked against the frame (`amf.relay.fits`).
- **Why not in the kernel:** `amf.assoc_down.releases_all`, which `main` has, says that after the step no context is owned by the association. Giving them up over several steps, as the UPF's sessions are, would need that law weakened and contexts kept whose gNB is gone.
- **What would unblock it:** either one is enough, in `edge/` and the frame's specification, which this branch does not touch: the edge takes a step's answer as several Actions frames, the last one marked, and runs them in order as one; or the frame from the kernel to the edge has no limit, as the 262144 octets protect the edge from nothing there: the kernel is its own child and the bound on what the peers send is the one the other way.
