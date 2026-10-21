# Real same-F native terminal classification

Official435 radii001, terminal003 and unique Audit001 PASS. ALL13 owned/std3, three public full types/axiom printouts; two math modules/207 lines. One deprecated-name lint in radii001 is retained; terminal003/audit001 have no warnings. Original terminal001/002 diagnostics remain (missing existing import, then missing locally instantiated epsilon positivity). Source is unchanged since the successful receipts.

## Exact completed producer

In the original `CappedCylinder (U:Set P)` with its real physical ends, `D : GradientLikeStrip fiveModel g a b crit` and its real `F : RelativeGradientFlow D`:

```lean
theorem terminal_classification (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : g x ∈ Icc a b) :
    x ∈ F.bottom ∨ ∃ p hp, x ∈ F.nativeCaptured p hp
```

Only C∞ regularity of the ORIGINAL function and closed-strip membership are extra inputs. `a≤b` follows from hx. No common epsilon, terminal/classifier certificate, no-return property, SCC/SC, Boundaryless instance, or changed D/F is assumed. DS170's nativeCaptured is actual orbit membership in an original stable slice, not an abstract terminal bundle. For actual R′, C∞ in fiveModel is the already used coordinate change of R′.data.smooth (NativeRelativeGradientStrip:42–44).

## Internally produced pointwise margins

Reference Terminal:319 trichotomy takes one epsilon>0 with `r₀p²<2epsilon` and `8epsilon<rmp²` simultaneously at every p. The arbitrary original D supplier does not assert that common margin. We do not declare it available.

The audited public definition `terminalEpsilon D p` uses `(rmp²+4r₀p²)/16` on crit, with an unused off-crit fallback 1. The audited `terminal_epsilon_bounds` derives positivity and BOTH required margins from the actual D.hrm field `2r₀p<rmp`. Thus the same fixed D/F supplies every local analytic input without reconstruction or a new numeric assumption.

The proof strongly inducts on the cardinality of the ACTUAL finite set `crit.filter (fun q => g q-terminalEpsilon D q<g y)`. All three nonuniform steps are explicit:

- Existing `F.mem_regularFlowDomain_or_exists_throughBall` accepts a radius FUNCTION, so use p↦sqrt(2epsilon_p). In the regular-flow alternative the actual function drops at speed one to a; current native bottom handles genuine descent below a.
- In the accessed chart r, zero negative part directly witnesses DS170 nativeCaptured. Otherwise the already proved native `F.exists_exit_desc` gives a real controlled trajectory to value g r-epsilon_r. The normal form plus actual flow monotonicity prove g r-epsilon_r<g y, so r belongs to the old filter.
- Other q stay in the old filter solely because the SAME function value decreases, requiring NO comparison between epsilon_q and epsilon_r. The real exit equality removes r from the new strict filter, so its cardinal drops.

The b-endpoint uses actual D.unit=-1, F's derivative and the existing sub_le_f_flow bound to enter the open band. The a-endpoint uses current mem_bottom_of_le. DS170's actual flow_mem_nativeCaptured_iff transports captured membership back to the original point; its proof is reused.

## Fixed supplier boundary

Direct source bindings in environment/compile-bindings.json compare exactly four used sources with fixed Git blobs:

- NativeBottomBasinSeparation: `761a35f09ca398d12571431092c1932861f35305`.
- DS170 NativeBasinCaptured: `11a5c82eb4fa9c703990d0cfa3af24e91c68d41b`, real main003/Audit001.
- NativeModelFlowExits: `ff37ddebe2440f0f11897ca7529f34c79ab7acb8`.
- NativeThickFlowRegions: fixed existing integrated source `4852636ff04237b0797f7ca9b058712eaa1f99bf` (this later source is NOT in ff37dde). Its inherited native regular-flow stack is a frozen package boundary; no full closure/hash census or clean-build claim is made.

The actual index-zero basin ancestor is `48c3b96468e27f69cbe67cf44f53d1a40f7f71fe`. All existing compiled native/reference objects were reused; no dependency compilation or Git mutation occurred.

## Next actual geometric consumer

This terminal covers the real points needed by original Bridge.lean's `leftSphere_terminal` and critical-height classifier induction. The next native geometric target, in the SAME W/D/F context, is:

```lean
(hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
{r : CappedCylinder (U:Set P)} (hr : r ∈ crit)
{eta : ℝ} (heta : 0<eta) (hrm : 8*eta<D.rm r hr^2)
{w : CappedCylinder (U:Set P)}
(hw : w∈(D.chart r hr).χ '' (D.chart r hr).leftModelSphere eta) ⊢
w∈F.bottom ∨ ∃ p hp, p≠r ∧ g p<g r ∧ w∈F.nativeCaptured p hp
```

This is a proposed next obligation, not a theorem declared here. The actual sphere has value g r-eta and lies in the real original strip. Current terminal_classification gives bottom or a genuine stable-slice entry. The native captured critical-height bound, proved from that entry by the existing stable-slice ODE and actual flow monotonicity, gives g p≤g w=g r-eta<g r. Hence p≠r. No desired lower-critical capture is an input.

Root/DS can now assemble the real native base classifier from current bottom separation, DS170 separation and actual openness/invariance; the full expanded target is already in native_bottom_basin_separation/HANDOFF.md. Terminal coverage is now a theorem instead of a desired classifier input.

Still OPEN: native armsAgree/extension induction, actual suitable index-one arm/bridge, isolation, cancellation, real compactstrip connectedness and lower input, working FullLevel connectedness/SC, and relative0/1 elimination. This finite terminal theorem does not solve the remaining infinite Casson/DET/Whitney/2–3 work or the original Freedman theorem.
