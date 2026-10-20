# Actual SAME-q closed-barrier no-entry and whole-belt critical crossing

Author-compiled checkpoint: six mathematical modules and Audit, official Lean 4.35.0, final exit0 with zero warnings. All16 owned declarations (including generated helpers) pass the standard-three-axiom audit and owned axiom/unsafe/partial/implementedBy rejection. verification.json binds every final source hash to its successful stable-source receipt. No prior reference was rebuilt, no prior/root source edited, and no Git/index operation was performed.

## Exact CP1

Fix the SAME original `Dq : MorseChart 5 2 two_le_five c fiveModel g`, h=handleHeight Dq=r², rho with 0<rho<r, and the actually produced

```
F : ActualRadialExteriorField Dq (safeSlab Dq rho) (matchingAnnulus Dq rho),
Phi : ActualRadialExteriorFlow F.
```

The original literal energies are ell=c-h and upper=c+h/2=c+r²/2. The unchanged duration is T=upper-ell=3h/2. The rb barrier is the SAME original `closedChartBall Dq (barrierRadius Dq rho)` with rb=sqrt(2h+rho²).

The compiled theorem

```
flow_avoids_closed_barrier Phi D0 h_rho h_rho_r x
  (hx : g x=c-h)
  (havoid : x∉closedChartBall Dq rb)
  (ht : t∈Icc 0 T) :
  Phi.flow x t∉closedChartBall Dq rb
```

proves avoidance of the CLOSED barrier throughout the entire crossing interval. It does not merely exclude entering the open ball and does not assume that the trajectory is protected.

## Genuine first-contact and scalar argument

1. `exists_first_closed_contact` proves the topological entrance step. Intersect the closed hitting-time preimage with compact Icc[0,t]. A compact minimum exists if a hit occurs. Since the initial point is outside the closed set, this first time is strictly positive. The theorem also proves no earlier hit. For any prescribed open subset O of the closed set, continuity and a short preceding interval rule out first contact in O. The first-contact time, minimality and boundary behavior are all outputs.

2. Apply it to the actual original closed rb chart ball and actual original open rb chart ball. Compactness/closedness, openness and open⊆closed are the previously proved genuine original-chart facts. No replacement model ball is substituted in W.

3. `closed_barrier_contact_coordinates` reconstructs the actual first contact in the SAME source chart. Its model norm is exactly rb: a smaller norm would put the contact in the excluded open ball. The original chart inverse identity is justified by the proved rb<Dq.R. Thus the ORIGINAL `actualRadiusSq Dq` equals rb² there.

4. The strict original radii r1<rb<r2 give an actual OPEN chart annulus around that first contact. `isOpen_openShellAnnulus` proves its openness from original source-radius bounds. Continuity of the actual flow provides a genuine preceding interval [u,s], with 0≤u<s, lying in this annulus. The existing actual `height_mem_crossing_slab` puts every point of this interval in the SAME literal original closed height slab. Therefore this entire preceding interval lies in the actual closed matching annulus A.

5. `hasDerivAt_local_observable` is the local integral-curve chain rule: only differentiability of the scalar observable at the current actual point is needed. `hasDerivAt_radiusSq_flow_zero` proves the original inverse-chart radius² is differentiable there, using the actual native inverse chart and the split Euclidean Morse norm-square calculus, and applies the already produced WHOLE-A radius_rate_shell=0. No global smoothness of the inverse chart outside its genuine region is asserted.

6. `radiusSq_flow_constant_on_interval` applies the real mean-value theorem on the actual preceding closed interval to prove radius² constant. At its earlier point u it therefore still equals rb². The actual inverse chart/source identity puts that earlier point in the original CLOSED rb ball, contradicting the formally proved first-contact minimality.

No no-entry, trajectory-safety, desired local-track agreement or replacement field/flow certificate appears as a final premise of CP1.

## Exact CP2

`flow_mem_safeSlab` combines the actual no-entry conclusion with the proved original height-slab containment. Avoidance of the CLOSED barrier implies avoidance of the OPEN ball removed in the constructed safeK. Therefore the ACTUAL full trajectory belongs to K throughout0≤t≤T.

`flow_original_height_eq` now uses the produced field's actual dg=1 on K. The scalar derivative of g(Phi(x,t))-t is zero on the full time interval; the mean-value theorem and Phi.initial give

```
g (Phi.flow x t)=g x+t.
```

`flow_reaches_original_outgoing` specializes this to T and proves the unchanged original outgoing value

```
g (Phi.flow x T)=c+(handleRadius Dq)^2/2.
```

No regular native band through q is assumed. The global height bounds used at CP1 came from the constructed global rate bounds[0,1], and exact rate1 is only used after actual safeK membership has been proved.

## Original-data and actual WHOLE incoming belt consumers

`exists_joint_protected_critical_flow D0 J q hq h_rho h_rho_r hOnly hB hT` internally obtains the genuine safe-set field from `exists_joint_safe_slab_field` and its actual complete smooth native flow. Its output gives all CP1/CP2 statements for EVERY actual original incoming point outside the original closed barrier. The SAME J/q supplies the true original chart center/native interior internally.

The terminal theorem

```
exists_actual_whole_belt_critical_crossing
  D0 D2 h2 J q hkq hQ B hOnly hB hT h_epsilon
```

further composes the earlier actual Sard/tube-clearance/barrier producer. It INTERNALLY produces:

- a small original p-belt displacement a', with ||a'||<epsilon and ||a'||<r_p/4;
- a genuine clearance radius0<rho<r_q;
- an actual globally smooth compact native field F on the constructed safeK/A and its actual complete flow Phi;
- for EVERY u in the WHOLE actual moved p-belt and EVERY0≤t≤T, avoidance of the SAME original CLOSED rb barrier, actual safeK membership, and original height ell+t;
- at T, the SAME original q outgoing height c_q+r_q²/2 for EVERY belt point.

The earlier genuine whole-belt barrier disjointness is used directly to supply each initial CLOSED-barrier avoidance premise. The proof uses only the prior INCOMING TRACE reconstruction of the chart ball in the original normal attaching tube; it makes no false full5D-ball⊆4D-tube assertion.

Neither rho nor a desired field, flow, no-entry/safety certificate or trajectory agreement is a final input of this terminal statement. The prior regular-band transport B is a real existing smooth transport from the original p-belt level to q's incoming level. It does not cross q's critical height.

## Exact retained real premises

The terminal retains original smooth P and T2 P, actual OriginalMorseData and SAME original J/q index-two chart, true singleton native critical POINT in the literal q crossing slab, BOTH original physical functions noncritical on the ENTIRE same closed slab, the actual prior genuine regular transport B with its true endpoint memberships, and a positive displacement tolerance epsilon.

The point singleton may be supplied by the earlier compiled SAME-function injective-critical-values + genuine punctured-gap + original h<delta corollary. This proof does not silently manufacture that bound or move an old g chart into a rebuilt distinct-value function. Whole-window physical-end regularity remains real.

## Scope boundary and exact next consumer

This checkpoint proves actual forward protected trajectories and the WHOLE actual incoming moved belt's pointwise original outgoing-level arrival. It is no longer merely a field or hypothetical no-entry wrapper.

It does not yet construct the protected FULL-LEVEL complement endpoint map with smooth inverse, prove backward no-entry for arbitrary outgoing points, identify the map with the earlier explicit SAME-Dq local complement chart on an open overlap, or prove compatibility with the original full handle attachment. The complete ambient flow has its existing group law, but whole outgoing-complement surjectivity and the geometric local identification require their own proof.

Both original physical ends retain the existing field tangency and flow endSET preservation; no pointwise-end-fixed claim is added. No Whitney disk/framing/DET/cancellation/product/original Poincare conclusion is claimed.

A precise next supplier is the backward analogue from original outgoing points outside the SAME closed barrier, using negative-time inequalities derived from the existing height_monotone and height_sub_time_antitone statements, and the SAME whole-annulus zero-radius derivative, followed by exact backward rate1. That can yield the protected complement endpoint inverse. Separately prove equality to the original explicit local crossing by actual ODE uniqueness on a genuine open overlap before any attachment-compatibility claim.
