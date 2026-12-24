import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteProbes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite actual source-labelled hit sets on a compact Whitney part.
There is no duplication of the actual sphere source at overlapping
hemisphere coordinates: the finite chart sets are mapped back to the
tagged original source space before forming the union. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section FiniteActualHits

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (S : Stage2BalancedDETData P δ)

private def sphereProbeParam (b : Bool) (q : Euc 2) : SphereS2 :=
  if b then ⟨sphereS2HemispherePlus q,sphereS2HemispherePlus_mem_sphere q⟩
  else ⟨sphereS2HemisphereMinusOriented q,sphereS2HemisphereMinusOriented_mem_sphere q⟩

private def sphereProbeMap (i : ι) (b : Bool) (q : Euc 2) : M :=
  if b then (S.G₁ i).extMap (sphereS2HemispherePlus q,0)
  else (S.G₁ i).extMap (sphereS2HemisphereMinusOriented q,0)

private lemma sphereProbeMap_sm (i : ι) (b : Bool) :
    ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (sphereProbeMap S i b) := by
  cases b
  · change ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞
      (fun q => (S.G₁ i).extMap (sphereS2HemisphereMinusOriented q,0))
    exact (S.G₁ i).contMDiff_extMap.comp (contDiff_sphereS2HemisphereMinusOriented.prodMk contDiff_const).contMDiff
  · change ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞
      (fun q => (S.G₁ i).extMap (sphereS2HemispherePlus q,0))
    exact (S.G₁ i).contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff

private lemma sphereProbeMap_eq_core (i : ι) (b : Bool) (q : Euc 2) :
    sphereProbeMap S i b q = (S.G₁ i).core (sphereProbeParam b q) := by
  cases b
  · exact (S.G₁ i).extMap_eq ⟨sphereS2HemisphereMinusOriented q,
      sphereS2HemisphereMinusOriented_mem_sphere q⟩ ⟨0,mem_closedBall_self zero_le_one⟩
  · exact (S.G₁ i).extMap_eq ⟨sphereS2HemispherePlus q,
      sphereS2HemispherePlus_mem_sphere q⟩ ⟨0,mem_closedBall_self zero_le_one⟩

private lemma norm_sq_coord_le {q : Euc 2} (hq : q ∈ Metric.closedBall (0:Euc 2) 1) :
    q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  have hn : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
  have hsq : ‖q‖^2 ≤ 1 := by nlinarith [norm_nonneg q]
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs,sq_abs] using hsq

private lemma sphereProbeMap_transverse (i : ι) {α : Euc 2 → M} {p : Euc 2}
    (htr : ∀ u : SphereS2, IsManifoldTransverseAt 4 α
      (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (b : Bool) {q : Euc 2} (hq : q ∈ Metric.closedBall (0:Euc 2) 1) :
    IsManifoldTransverseAt 4 α (sphereProbeMap S i b) p q := by
  let u := sphereProbeParam b q
  have hcore := sphereProbeMap_eq_core S i b q
  have hns := norm_sq_coord_le hq
  cases b
  · have hu_le : u.1 2 ≤ 0 := by
      change (q 0 ^ 2+(-q 1) ^ 2-1)/stereoDenom (WithLp.toLp 2 ![q 0,-q 1]) ≤ 0
      rw [neg_sq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (stereoDenom_pos _).le
    by_cases hu_lt : u.1 2 < 0
    · have hmap : sphereLocalCoreMap4D (S.G₁ i) u = sphereProbeMap S i false := by
        funext v
        simp [sphereLocalCoreMap4D,sphereLocalParam4D,not_le.mpr hu_lt,sphereProbeMap]
      have hcoord : sphereLocalCoord4D u = q := by
        unfold sphereLocalCoord4D
        rw [ite_eq_right (not_le.mpr hu_lt)]
        change sphereUMinus u = q
        exact sphereUMinus_sphereS2HemisphereMinusOriented q
      simpa only [hmap,hcoord] using htr u
    · have hu0 : u.1 2 = 0 := le_antisymm hu_le (not_lt.mp hu_lt)
      have hmap : sphereLocalCoreMap4D (S.G₁ i) u = sphereProbeMap S i true := by
        funext v
        simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu0,sphereProbeMap]
      have hcoord : sphereLocalCoord4D u = sphereUPlus u := by
        unfold sphereLocalCoord4D; rw [ite_eq_left (by simpa [hu0])]; rfl
      have hqcoord : sphereUMinus u = q :=
        sphereUMinus_sphereS2HemisphereMinusOriented q
      intro heq
      have hhit : α p = (S.G₁ i).core u := heq.trans hcore
      have hplus : sphereProbeMap S i true (sphereUPlus u) = (S.G₁ i).core u := by
        unfold sphereProbeMap
        have hh := sphereS2HemispherePlus_uPlus (y := u) (by linarith)
        change (S.G₁ i).extMap (sphereS2HemispherePlus (sphereUPlus u),0) = _
        rw [hh]; exact (S.G₁ i).extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩
      have htrplus := htr u
      rw [hmap,hcoord] at htrplus
      have hsg := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient (hhit.trans hplus.symm)).mpr htrplus
      have hcompat := manifoldTransverseSign4D_sphere_hemi_compat P.orient (S.G₁ i) α p u hhit
        (by linarith) (by linarith)
      change manifoldTransverseSign4D P.orient α (sphereProbeMap S i true) p (sphereUPlus u) =
        manifoldTransverseSign4D P.orient α (sphereProbeMap S i false) p (sphereUMinus u) at hcompat
      rw [hqcoord] at hcompat
      exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient heq).mp (hcompat ▸ hsg)) heq
  · have hu_ge : 0 ≤ u.1 2 := by
      change 0 ≤ (1-q 0 ^ 2-q 1 ^ 2)/stereoDenom q
      exact div_nonneg (by linarith) (stereoDenom_pos q).le
    have hmap : sphereLocalCoreMap4D (S.G₁ i) u = sphereProbeMap S i true := by
      funext v
      simp [sphereLocalCoreMap4D,sphereLocalParam4D,hu_ge,sphereProbeMap]
    have hcoord : sphereLocalCoord4D u = q := by
      unfold sphereLocalCoord4D
      rw [ite_eq_left hu_ge]
      change sphereUPlus u = q
      exact sphereUPlus_sphereS2HemispherePlus q
    simpa only [hmap,hcoord] using htr u

private lemma sphereProbeParam_local (u : SphereS2) :
    ∃ b : Bool, sphereProbeParam b (sphereLocalCoord4D u) = u := by
  by_cases h : 0 ≤ u.1 2
  · refine ⟨true,Subtype.ext ?_⟩
    unfold sphereLocalCoord4D
    rw [ite_eq_left h]
    change sphereS2HemispherePlus (sphereUPlus u) = u.1
    exact sphereS2HemispherePlus_uPlus (by linarith)
  · refine ⟨false,Subtype.ext ?_⟩
    unfold sphereLocalCoord4D
    rw [ite_eq_right h]
    change sphereS2HemisphereMinusOriented (sphereUMinus u) = u.1
    exact sphereS2HemisphereMinusOriented_uMinus (by linarith)

/-- Finiteness of all original source-labelled intersections with one
compact smooth patch. The local sphere orientation choice covers both
hemispheres, including their equator. The final set is in the tagged
actual domain, so it counts each source only once. -/
theorem stage3_finite_actual_core_hits_on_compact
    {α : Euc 2 → M} {A V : Set (Euc 2)}
    (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α V)
    (htrD : ∀ p ∈ A, ∀ i (x : ClosedD2), IsManifoldTransverseAt 4 α (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ A, ∀ i (u : SphereS2), IsManifoldTransverseAt 4 α
      (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) :
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ A ∧ α pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite := by
  classical
  let C := α '' A
  have hC : IsCompact C := hA.image_of_continuousOn (hsm.continuousOn.mono hAV)
  let J : Set ι := {i | ((Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing) ∩ C).Nonempty}
  have hJ : J.Finite := S.FG_lf.finite_nonempty_inter_compact hC
  let FQ (i : ι) : Set (Euc 2 × Euc 2) :=
    {q | q.1 ∈ A ∧ q.2 ∈ Metric.closedBall (0:Euc 2) 1 ∧ α q.1 = discCoreMap4D (S.F₁ i) q.2}
  have hFQ (i : ι) : (FQ i).Finite := by
    have hf : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (discCoreMap4D (S.F₁ i)) :=
      (S.F₁ i).contMDiff_extMap.comp
        (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact finite_manifold_transverse_intersections (by norm_num : 2+2=4)
      hA hV hAV hsm (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hf.contMDiffOn
      (fun p hp q hq => htrD p hp i ⟨q,hq⟩)
  let GQ (i : ι) (b : Bool) : Set (Euc 2 × Euc 2) :=
    {q | q.1 ∈ A ∧ q.2 ∈ Metric.closedBall (0:Euc 2) 1 ∧ α q.1 = sphereProbeMap S i b q.2}
  have hGQ (i : ι) (b : Bool) : (GQ i b).Finite :=
    finite_manifold_transverse_intersections (by norm_num : 2+2=4)
      hA hV hAV hsm (isCompact_closedBall _ _) isOpen_univ (subset_univ _) (sphereProbeMap_sm S i b).contMDiffOn
      (fun p hp q hq => sphereProbeMap_transverse S i (htrG p hp i) b hq)
  let FQ' (i : ι) : Set (Euc 2 × ClosedD2) :=
    {q | q.1 ∈ A ∧ α q.1 = (S.F₁ i).core q.2}
  have hFQ' (i : ι) : (FQ' i).Finite := by
    refine ((hFQ i).preimage (Set.injOn_of_injective
      (f := fun q : Euc 2 × ClosedD2 => (q.1,q.2.1))
        (by
          intro a b h
          exact Prod.ext (congrArg (fun q : Euc 2 × Euc 2 => q.1) h)
            (Subtype.ext (congrArg (fun q : Euc 2 × Euc 2 => q.2) h))))).subset ?_
    intro q hq
    exact ⟨hq.1,q.2.2,hq.2.trans (discCoreMap4D_eq_core _ _).symm⟩
  let R (i : ι) : Set (Euc 2 × SheetDom ι) :=
    ((fun q : Euc 2 × ClosedD2 => (q.1,Sum.inl (i,q.2))) '' FQ' i) ∪
    ⋃ b : Bool, (fun q : Euc 2 × Euc 2 => (q.1,Sum.inr (i,sphereProbeParam b q.2))) '' GQ i b
  have hR (i : ι) : (R i).Finite :=
    ((hFQ' i).image _).union (Set.finite_iUnion fun b => (hGQ i b).image _)
  refine (hJ.biUnion (fun i _ => hR i)).subset ?_
  rintro ⟨p,a⟩ ⟨hp,he⟩
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · have hi : i ∈ J := ⟨(S.F₁ i).core x,Or.inl ((S.F₁ i).range_core_subset ⟨x,rfl⟩),⟨p,hp,he⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,Or.inl ⟨(p,x),⟨hp,he⟩,rfl⟩⟩
  · have hi : i ∈ J := ⟨(S.G₁ i).core u,Or.inr ((S.G₁ i).range_core_subset ⟨u,rfl⟩),⟨p,hp,he⟩⟩
    obtain ⟨m,surf,_,_,hcov⟩ := exists_stage3_finite_surface_probes S (U := {(S.G₁ i).core u}) isCompact_singleton
    obtain ⟨_,_,hcoord⟩ := hcov i u (by simp)
    obtain ⟨b,hb⟩ := sphereProbeParam_local u
    have hhit : α p = sphereProbeMap S i b (sphereLocalCoord4D u) := by
      rw [sphereProbeMap_eq_core,hb]; exact he
    exact Set.mem_iUnion₂.mpr ⟨i,hi,Or.inr (Set.mem_iUnion.mpr ⟨b,
      ⟨(p,sphereLocalCoord4D u),⟨hp,hcoord,hhit⟩,by change (p,Sum.inr (i,sphereProbeParam b (sphereLocalCoord4D u))) = _; rw [hb]⟩⟩)⟩

end FiniteActualHits

#print axioms stage3_finite_actual_core_hits_on_compact
end Poincare4DModern.Core
