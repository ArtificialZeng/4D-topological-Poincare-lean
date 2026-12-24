import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_04_CollarThinAndArrivalRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Constant normal thinning of a punctured cap, including its boundary.
The global smooth core function is unchanged, not merely its values on
the closed disk; hence transverse signs and pairing data are untouched. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

set_option maxHeartbeats 1000000 in
theorem cdx25B2_thin_sphere_cap
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      (∀ z : Euc4, C'.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,c • (euc4ToEuc2Prod z).2))) ∧
      (∀ q : attachingRegion, b'.map q = b.map
        ⟨(q.1.1,⟨c • q.1.2.1,mem_closedBall_zero_iff.mpr (by
          rw [norm_smul,Real.norm_of_nonneg hc.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans
            (mem_closedBall_zero_iff.mp q.1.2.2))⟩),q.2⟩) ∧
      C'.disc.core = C.disc.core ∧ discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  let A : StandardHandle → StandardHandle := fun p =>
    (p.1,⟨c • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans
        (mem_closedBall_zero_iff.mp p.2.2))⟩)
  let B : attachingRegion → attachingRegion := fun q => ⟨A q.1,q.2⟩
  let T := SmoothEucDiffeo.v3NormalLift (swarmNormalScale2D c hc)
  have hT (u v : Euc 2) : T.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,c • v) := by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1,
      c • (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm : Continuous (fun p : StandardHandle => c • p.2.1) :=
    (continuous_subtype_val.comp continuous_snd).const_smul c
  have hA : Continuous A := continuous_fst.prodMk (hnorm.subtype_mk _)
  have hAi : Injective A := by
    intro p q h
    have hfst := congrArg (fun z : StandardHandle => z.1) h
    change p.1 = q.1 at hfst
    have hsnd := congrArg (fun z : StandardHandle => z.2.1) h
    change c • p.2.1 = c • q.2.1 at hsnd
    exact Prod.ext hfst (Subtype.ext (smul_right_injective (Euc 2) hc.ne' hsnd))
  have hB : Continuous B := (hA.comp continuous_subtype_val).subtype_mk _
  have hBi : Injective B := fun p q h => Subtype.ext (hAi (congrArg Subtype.val h))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b' : FramedDiskBoundary M K := {
    map := b.map ∘ B
    isEmbedding := ((b.isEmbedding.continuous.comp hB).isClosedEmbedding
      (b.isEmbedding.injective.comp hBi)).isEmbedding
    disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨q,rfl⟩; exact ⟨B q,rfl⟩) }
  let D : CInfFramedDisc b' := {
    framing := ⟨C.disc.framing ∘ A,C.disc.framing.continuous.comp hA⟩
    agrees_boundary := fun q => C.disc.agrees_boundary (B q)
    disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨A p,rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U,hU,hi⟩ := C.disc.locally_injective (A p)
      exact ⟨A ⁻¹' U,hA.continuousAt.preimage_mem_nhds hU,fun u hu v hv he => hAi (hi hu hv he)⟩
    extMap := C.disc.extMap ∘ T.toEquiv
    contMDiff_extMap := C.disc.contMDiff_extMap.comp T.contDiff_toFun.contMDiff
    extMap_eq := fun p => by
      change C.disc.extMap (T.toEquiv (euc2ProdToEuc4 (p.1.1,p.2.1))) = C.disc.framing (A p)
      rw [hT]
      exact C.disc.extMap_eq (A p) }
  let C' : SmoothCap4D b' := {
    disc := D
    bij_fderiv := fun p => by
      let z := handleToEuc4 p
      let e := chartAt Euc4 (C.disc.extMap (T.toEquiv z))
      have hch : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (C.disc.extMap (T.toEquiv z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      have hDc : DifferentiableAt ℝ (e ∘ C.disc.extMap) (T.toEquiv z) :=
        ((hch.comp _ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ T.toEquiv) z)
      rw [fderiv_comp _ hDc (T.contDiff_toFun.differentiable (by simp) _)]
      have hTz : T.toEquiv z = handleToEuc4 (A p) := hT p.1.1 p.2.1
      exact (show Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) (T.toEquiv z)) by
        dsimp only [e]; rw [hTz]; exact C.bij_fderiv (A p)).comp (T.bijective_fderiv z)
    open_disj_bdy := C.open_disj_bdy.mono
      (by rintro _ ⟨p,hp,rfl⟩; exact ⟨A p,hp,rfl⟩)
      (by rintro _ ⟨p,rfl⟩; exact ⟨B p,rfl⟩) }
  have hext (z : Euc4) : C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,c • (euc4ToEuc2Prod z).2)) := by
    change C.disc.extMap (T.toEquiv z) = _
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z,hT,euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨b',C',hext,fun q => rfl,?_,?_,?_,?_⟩
  · ext u
    change C.disc.framing (A (u,⟨0,mem_closedBall_self zero_le_one⟩)) =
      C.disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩)
    congr 1
    exact Prod.ext rfl (Subtype.ext (smul_zero _))
  · funext u
    unfold discCoreMap4D
    rw [hext,euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero]
  · rintro _ ⟨p,rfl⟩
    exact ⟨A p,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨A p,hp,rfl⟩

#print axioms cdx25B2_thin_sphere_cap
end Poincare4DModern.Core
