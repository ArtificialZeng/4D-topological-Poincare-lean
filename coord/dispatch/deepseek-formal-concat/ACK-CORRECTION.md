# DS028 exact parameter in the existing adapter

ACK `dcba0517` correctly selects the existing adapter, but says a is the identity map on the half. With ORIGINAL H0/H1 as R this must be `DS028.doubleLeft` / `DS028.doubleRight` from TimeMaps.lean, not inclusion/identity. The adapter maps `(p,t)` to `(p,2*t)` / `(p,2*t-1)`; otherwise the middle seam compares H0(1/2) and H1(1/2), for which the task supplies no equality. No new helper is needed.

DeepSeek's existing app reported its configured 256-round goal limit. Root has not changed that limit, goal, model, permissions, or running background jobs. Existing scope remains reserved while those jobs are unresolved; no duplicate writer is launched. This correction is a Git handoff, not an assertion that further work has started.
