# Blockers

One entry per blocker: ticket, what was tried, smallest reproduction, what would unblock it.

## The edge ends on an Actions frame larger than 262144 octets, and one NGAP association going down can make one

- **What:** every step that gives up the UE contexts of one association answers for all of them in one Actions frame: the association going down, and its NG Setup again (`R.Route.reset`). The edge takes at most 262144 octets and ends on more, so every other association and the UPF's go with it.
- **Measured** on the kernel of this branch, the Actions body for n UEs with one PDU session each, all on that gNB: 70 octets and 30 per session (3000 sessions 90070, 9000 sessions 270070), two actions each; the first that does not fit is the 8736th session. With every UE in an N2 handover at once, 117 octets per UE when the target's association goes (3000 UEs 350942, the first that does not fit is the 2242nd) and 61 when the source's does (the 4299th). The 16-bit action count is never the first limit. It takes as many real UEs on one gNB; no message of a gNB without them does it.
- **Not affected:** what an association with the UPF leaves behind goes one session per step (`smf.upf.sessions_lost`), and every other step answers for one UE, its relayed octets checked against the frame (`amf.relay.fits`).
- **Why not in the kernel:** `amf.assoc_down.releases_all`, which `main` has, says that after the step no context is owned by the association. Giving them up over several steps, as the UPF's sessions are, would need that law weakened and contexts kept whose gNB is gone.
- **What would unblock it:** either one is enough, in `edge/` and the frame's specification, which this branch does not touch: the edge takes a step's answer as several Actions frames, the last one marked, and runs them in order as one; or the frame from the kernel to the edge has no limit, as the 262144 octets protect the edge from nothing there: the kernel is its own child and the bound on what the peers send is the one the other way.
