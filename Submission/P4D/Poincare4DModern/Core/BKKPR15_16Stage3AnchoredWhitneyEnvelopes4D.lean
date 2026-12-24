import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyRadiusBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalCancellationReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Fixed, incident Whitney-carrier envelopes for the global Casson stage.
The Whitney carriers may meet one another; neither their interiors nor the
whole original sheet carriers must be pairwise disjoint. If all local edits
are supported within these prescribed envelopes, no iterative expansion of
the control radius is required. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section General

variable {M : Type*} [MetricSpace M] [LocallyCompactSpace M]
  {ι κ : Type*} {r : M → HalfLine}

/-- A family of controlled Whitney carriers is locally finite if each
contains a point of the corresponding member of a locally finite family
of boundary curves. Pairwise disjointness of the Whitney interiors is not
required. -/
theorem stage3_locallyFinite_anchored_carriers
    (hr : Continuous r) (hp : Tendsto r (cocompact M) (cocompact HalfLine))
    {B W : κ → Set M} (hB_lf : LocallyFinite B)
    (hanchor : ∀ k, (B k ∩ W k).Nonempty)
    (σ : ControlRadius) (hWsmall : ∀ k, HasControlDiameter r σ (W k)) :
    LocallyFinite W := by
  refine locallyFinite_of_proper_r_proximity hr hp hB_lf ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic σ R
  refine ⟨R + C, ?_⟩
  intro k x hx hxr
  obtain ⟨y, hyB, hyW⟩ := hanchor k
  have hd := (hWsmall k x hx y hyW).le.trans (hC _ hxr)
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨y, hyB, by linarith [(abs_le.mp hd').1]⟩

/-- Fixed incidence sets record the original sheets meeting a Whitney
carrier; no new incidence is inserted just because two Whitney carriers
intersect each other. -/
def stage3WhitneyIncidence (A : ι → Set M) (W : κ → Set M) (i : ι) : Set κ :=
  {k | (A i ∩ W k).Nonempty}

/-- Each original sheet may use all the already chosen Whitney carriers
that touch it. For a controlled locally finite Whitney family, this is a
compact, control-small, locally finite envelope. -/
def stage3WhitneyEnvelope (A : ι → Set M) (W : κ → Set M) (i : ι) : Set M :=
  A i ∪ ⋃ k ∈ stage3WhitneyIncidence A W i, W k

theorem stage3WhitneyIncidence_finite
    {A : ι → Set M} {W : κ → Set M}
    (hA : ∀ i, IsCompact (A i)) (hWlf : LocallyFinite W) (i : ι) :
    (stage3WhitneyIncidence A W i).Finite := by
  simpa only [stage3WhitneyIncidence, Set.inter_comm] using
    hWlf.finite_nonempty_inter_compact (hA i)

theorem stage3WhitneyEnvelope_compact
    {A : ι → Set M} {W : κ → Set M}
    (hA : ∀ i, IsCompact (A i)) (hW : ∀ k, IsCompact (W k))
    (hWlf : LocallyFinite W) (i : ι) :
    IsCompact (stage3WhitneyEnvelope A W i) :=
  (hA i).union
    ((stage3WhitneyIncidence_finite hA hWlf i).isCompact_biUnion fun k _ => hW k)

theorem stage3WhitneyEnvelope_locallyFinite
    {A : ι → Set M} {W : κ → Set M}
    (hAlf : LocallyFinite A) (hWlf : LocallyFinite W) (hW : ∀ k, IsCompact (W k)) :
    LocallyFinite (stage3WhitneyEnvelope A W) := by
  intro p
  obtain ⟨U,hU,hUfin⟩ := hAlf p
  obtain ⟨V,hV,hVfin⟩ := hWlf p
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  refine (hUfin.union (hVfin.biUnion fun k _ => hAlf.finite_nonempty_inter_compact (hW k))).subset ?_
  rintro i ⟨x,hx,hxUV⟩
  rcases hx with hx | hx
  · exact Or.inl ⟨x,hx,hxUV.1⟩
  · obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,⟨x,hxk,hxUV.2⟩,hk⟩)

theorem stage3WhitneyEnvelope_control_small
    {A : ι → Set M} {W : κ → Set M} (ε : ControlRadius)
    (hAs : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (A i))
    (hWs : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (W k))
    (i : ι) :
    HasControlDiameter r ε (stage3WhitneyEnvelope A W i) := by
  let I := stage3WhitneyIncidence A W i
  have hE : stage3WhitneyEnvelope A W i = A i ∪ ⋃ k : I, W k.1 := by
    change A i ∪ (⋃ k ∈ I, W k) = _
    rw [iUnion_subtype]
  rw [hE]
  exact hasControlDiameter_star_union (hAs i) (fun k => hWs k.1)
    (fun k => k.2)

lemma subset_stage3WhitneyEnvelope (A : ι → Set M) (W : κ → Set M) (i : ι) :
    A i ⊆ stage3WhitneyEnvelope A W i := Set.subset_union_left

lemma carrier_subset_stage3WhitneyEnvelope {A : ι → Set M} {W : κ → Set M}
    {i : ι} {k : κ} (h : (A i ∩ W k).Nonempty) :
    W k ⊆ stage3WhitneyEnvelope A W i := by
  intro x hx
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,h,hx⟩)

end General

section Mixed

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- The actual balanced disc/dual-sphere carrier of an original index
has a two-link diameter bound through its distinguished geometric dual
point. This is a control estimate on the union, not a diagonal
cleanliness claim. -/
theorem Stage2BalancedDETData.initialCarrier_small (S : Stage2BalancedDETData P δ)
    (ρ : ControlRadius) (hδ : ∀ t, δ t ≤ chainControlRadius ρ 2 (by omega) t)
    (i : ι) : HasControlDiameter r ρ (Stage3InitialCarrier S i) := by
  let p := (S.F₁ i).core (S.diag_dual_pt i).1.1
  have hpF : p ∈ Set.range (S.F₁ i).framing :=
    (S.F₁ i).range_core_subset ⟨(S.diag_dual_pt i).1.1,rfl⟩
  have hpG : p ∈ Set.range (S.G₁ i).framing :=
    (S.G₁ i).range_core_subset ⟨(S.diag_dual_pt i).1.2,(S.diag_dual_pt i).2.symm⟩
  have hhop : ∀ x ∈ Stage3InitialCarrier S i,
      dist (r x) (r p) < δ (r x) ∧ dist (r p) (r x) < δ (r p) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨S.F₁_small i x hx p hpF, S.F₁_small i p hpF x hx⟩
    · exact ⟨S.G₁_small i x hx p hpG, S.G₁_small i p hpG x hx⟩
  refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
  refine ⟨![x,p,y],rfl,rfl,?_⟩
  intro j
  fin_cases j
  · exact lt_of_lt_of_le (hhop x hx).1 (hδ (r x))
  · exact lt_of_lt_of_le (hhop y hy).2 (hδ (r p))

/-- Actual preselected mixed Whitney carriers containing their own
boundary image can be anchored on the original families. They yield
a locally finite family, and each original disc/dual pair has a
compact control-small envelope containing every Whitney carrier
incident to that pair. The statement neither assumes nor asserts
that a Whitney move can be done yet. -/
theorem Stage3MixedWhitneyArcs.anchored_control_envelopes
    (D : Stage3MixedWhitneyArcs S)
    {W : D.κ → Set M} (hW : ∀ k, IsCompact (W k))
    (hW_boundary : ∀ k, D.image k ⊆ W k)
    (ε : ControlRadius)
    (hδ : ∀ t, δ t ≤ chainControlRadius (chainControlRadius ε 3 (by omega)) 2 (by omega) t)
    (hWsmall : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (W k)) :
    LocallyFinite W ∧
      (∀ i, IsCompact (stage3WhitneyEnvelope (Stage3InitialCarrier S) W i)) ∧
      LocallyFinite (stage3WhitneyEnvelope (Stage3InitialCarrier S) W) ∧
      (∀ i, HasControlDiameter r ε (stage3WhitneyEnvelope (Stage3InitialCarrier S) W i)) ∧
      (∀ k, W k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) W (D.pair k).disc) ∧
      (∀ k, W k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) W (D.pair k).sphere) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hMeet : ∀ k, (D.image k ∩ W k).Nonempty := by
    intro k
    let p := D.discArc k (Stage3MixedWhitneyArcs.endParam false)
    have hmem : p ∈ D.image k := Or.inl ⟨_,rfl⟩
    exact ⟨p,hmem,hW_boundary k hmem⟩
  have hWlf := stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
    D.locallyFinite_image hMeet (chainControlRadius ε 3 (by omega)) hWsmall
  have hAcpt (i : ι) : IsCompact (Stage3InitialCarrier S i) :=
    (isCompact_range (S.F₁ i).framing.continuous).union
      (isCompact_range (S.G₁ i).framing.continuous)
  refine ⟨hWlf, stage3WhitneyEnvelope_compact hAcpt hW hWlf,
    stage3WhitneyEnvelope_locallyFinite S.FG_lf hWlf hW,
    stage3WhitneyEnvelope_control_small ε
      (S.initialCarrier_small (chainControlRadius ε 3 (by omega)) hδ) hWsmall,
    ?_,?_⟩
  · intro k
    apply carrier_subset_stage3WhitneyEnvelope
    let q := D.discArc k (Stage3MixedWhitneyArcs.endParam false)
    have hq : q ∈ Set.range (D.discArc k) := ⟨_,rfl⟩
    exact ⟨q,Or.inl (D.discArc_sub k hq),hW_boundary k (Or.inl hq)⟩
  · intro k
    apply carrier_subset_stage3WhitneyEnvelope
    let q := D.sphereArc k (Stage3MixedWhitneyArcs.endParam false)
    have hq : q ∈ Set.range (D.sphereArc k) := ⟨_,rfl⟩
    exact ⟨q,Or.inr (D.sphereArc_sub k hq),hW_boundary k (Or.inr hq)⟩

end Mixed

#print axioms stage3_locallyFinite_anchored_carriers
#print axioms stage3WhitneyEnvelope_compact
#print axioms stage3WhitneyEnvelope_locallyFinite
#print axioms stage3WhitneyEnvelope_control_small
#print axioms Stage2BalancedDETData.initialCarrier_small
#print axioms Stage3MixedWhitneyArcs.anchored_control_envelopes

end Poincare4DModern.Core
