import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_44_SmoothNormalTrim4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The local trim can be chosen by a regular smooth product-coordinate
change, fixing the central core and all actual torus preimages. -/
theorem cdx24_exists_smoothTrimmedLocalBall_prod
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    ∃ g : Euc 2 × Euc 2 → Euc 2 × Euc 2,
      ContDiff ℝ ∞ g ∧ Bijective g ∧ (∀ p, Bijective (fderiv ℝ g p)) ∧
      (∀ u, g (u,0) = (u,0)) ∧
      let R := Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1
      let F : Euc 2 × Euc 2 → M := fun p => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 p)
      let B := F '' (g '' R)
      g '' R ⊆ R ∧ (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ B ∧
      B ⊆ s24cPunctureClosedBall S1 l j ∧ Disjoint B (cdx24LocalTrimBlockers S1 l j) := by
  let F : Euc 2 × Euc 2 → M := fun p => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 p)
  let D : Set (Euc 2) := Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)
  let R : Set (Euc 2 × Euc 2) := D ×ˢ Metric.closedBall (0 : Euc 2) 1
  let V : Set M := (S1.t l).torusMap j '' modelPuncturedTorus4D
  let T : Set (Euc 2 × Euc 2) := R ∩ F ⁻¹' V
  let C : Set (Euc 2 × Euc 2) := F ⁻¹' (cdx24LocalTrimBlockers S1 l j)
  have hF : Continuous F := (s24c_baseF_continuous S1 l).comp euc2ProdToEuc4CLM.continuous
  have hR : F '' R = s24cPunctureClosedBall S1 l j := cdx24_closedLocalBall_eq_prod_image S1 l j
  have hV : IsCompact V := SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))
  have hVT : V ⊆ F '' R := hR ▸ cdx24_localFill_torus_sub_closedBall S1 l j hn
  have hTc : IsCompact T :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (hV.isClosed.preimage hF)
  have hTC : Disjoint T C := by
    rw [Set.disjoint_left]; intro p hp hc
    exact Set.disjoint_left.mp (cdx24_ownTor_disj_localTrimBlockers S1 l j) hp.2 hc
  have hcont : R ∩ C ⊆ {p | ‖p.2‖ = 1} := by
    rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hc⟩
    have hu' : ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j := by
      simpa [D,Metric.mem_closedBall,dist_eq_norm] using hu
    have h1 : ‖u‖ ≤ 1 := by
      have ht := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
      rw [sub_add_cancel] at ht
      linarith [(S1.C l).size_in (S1.δ l) j]
    let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr h1⟩,⟨v,hv⟩)
    exact cdx24_localTrim_contact_normalBoundary S1 l j hn p hu' hc
  obtain ⟨g,hgc,hgb,hgD,hgf,hgz,hgfix,hgsub,hgdisj⟩ :=
    cdx24_exists_smooth_normal_trim (D := D) (isCompact_closedBall _ _) hTc.isClosed hTC hcont
  refine ⟨g,hgc,hgb,hgD,hgz,hgsub,?_,hR ▸ Set.image_mono hgsub,?_⟩
  · intro y hy
    obtain ⟨p,hp,he⟩ := hVT hy
    have hpV : p ∈ F ⁻¹' V := by change F p ∈ V; rw [he]; exact hy
    exact ⟨p,⟨p,hp,hgfix p ⟨hp,hpV⟩⟩,he⟩
  · rw [Set.disjoint_left]
    rintro y ⟨p,hp,rfl⟩ hc
    exact Set.disjoint_left.mp hgdisj hp hc

end

/-- Explicit linear coordinate transfer for the product normal trim. -/
def cdx24ProdCLE : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 where
  toFun := euc2ProdToEuc4
  invFun := euc4ToEuc2Prod
  left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
  right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
  map_add' p q := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_smul' r p := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  continuous_toFun := continuous_euc2ProdToEuc4
  continuous_invFun := continuous_euc4ToEuc2Prod

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The trimmed local ball has exactly the smooth chart interface consumed
by the existing local Step-C radial push lemma. -/
theorem cdx24_exists_smoothTrimmedLocalBall_chart
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    ∃ (U : Set Euc4) (Φ : Euc4 → M),
      IsOpen U ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ U ∧
      (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧ Set.InjOn Φ U ∧
      Φ (euc2ProdToEuc4 ((S1.C l).u j,0)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j,0)) ∧
      let R := euc2ProdToEuc4 '' (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ
        Metric.closedBall (0 : Euc 2) 1)
      let B := Φ '' R
      R ⊆ U ∧ (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ B ∧
        B ⊆ s24cPunctureClosedBall S1 l j ∧ Disjoint B (cdx24LocalTrimBlockers S1 l j) := by
  obtain ⟨g,hgc,hgb,hgd,hgz,hgr,htor,hsub,hdisj⟩ := cdx24_exists_smoothTrimmedLocalBall_prod S1 l j hn
  obtain ⟨U,hUo,hUR,hUc,hUb,hUi⟩ := kp.hLoc_chart S1 hProbe l j
  let G : Euc4 → Euc4 := fun z => cdx24ProdCLE (g (cdx24ProdCLE.symm z))
  let F := (S1.B.base l).F (S1.ρ l)
  let V := G ⁻¹' U
  let Φ := F ∘ G
  have hGc : ContDiff ℝ ∞ G := cdx24ProdCLE.contDiff.comp (hgc.comp cdx24ProdCLE.symm.contDiff)
  have hGb (z : Euc4) : Bijective (fderiv ℝ G z) := by
    have hg' := (hgc.differentiable (by simp) (cdx24ProdCLE.symm z)).hasFDerivAt
    have hG' := cdx24ProdCLE.hasFDerivAt.comp z (hg'.comp z cdx24ProdCLE.symm.hasFDerivAt)
    change Bijective (fderiv ℝ (cdx24ProdCLE ∘ g ∘ cdx24ProdCLE.symm) z)
    rw [hG'.fderiv]
    exact cdx24ProdCLE.bijective.comp ((hgd _).comp cdx24ProdCLE.symm.bijective)
  have hGinj : Injective G := cdx24ProdCLE.injective.comp (hgb.1.comp cdx24ProdCLE.symm.injective)
  have hVo : IsOpen V := hUo.preimage hGc.continuous
  have hΦc : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ V :=
    hUc.comp hGc.contMDiff.contMDiffOn (fun _ h => h)
  have hΦb : ∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := by
    intro z hz
    have hfcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
        (chartAt Euc4 (F (G z))) (chartAt Euc4 (F (G z))).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfd : DifferentiableAt ℝ (chartAt Euc4 (F (G z)) ∘ F) (G z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hfcd.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          (hUc.contMDiffAt (hUo.mem_nhds hz)))).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((chartAt Euc4 (F (G z)) ∘ F) ∘ G) z)
    rw [fderiv_comp z hfd (hGc.differentiable (by simp) z)]
    exact (hUb (G z) hz).comp (hGb z)
  have hΦi : Set.InjOn Φ V := fun _ hx _ hy he => hGinj (hUi hx hy he)
  have hR : euc2ProdToEuc4 '' (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ
        Metric.closedBall (0 : Euc 2) 1) ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    apply hUR
    refine ⟨g p,hgr ⟨p,hp,rfl⟩,?_⟩
    change cdx24ProdCLE (g p) = cdx24ProdCLE (g (cdx24ProdCLE.symm (cdx24ProdCLE p)))
    rw [cdx24ProdCLE.symm_apply_apply]
  have hCenter : Φ (euc2ProdToEuc4 ((S1.C l).u j,0)) = F (euc2ProdToEuc4 ((S1.C l).u j,0)) := by
    change F (cdx24ProdCLE (g (cdx24ProdCLE.symm (cdx24ProdCLE ((S1.C l).u j,0))))) = _
    rw [cdx24ProdCLE.symm_apply_apply,hgz]
    rfl
  refine ⟨V,Φ,hVo,hΦc,hΦb,hΦi,hCenter,hR,?_,?_,?_⟩
  all_goals
    have hEq : Φ '' (euc2ProdToEuc4 '' (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ
        Metric.closedBall (0 : Euc 2) 1)) =
      (fun p : Euc 2 × Euc 2 => F (euc2ProdToEuc4 p)) '' (g '' (Metric.closedBall ((S1.C l).u j)
        ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1)) := by
      ext y
      constructor
      · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
        refine ⟨g p,⟨p,hp,rfl⟩,?_⟩
        change F (cdx24ProdCLE (g (cdx24ProdCLE.symm (cdx24ProdCLE p)))) = y at he
        rw [cdx24ProdCLE.symm_apply_apply] at he
        exact he
      · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
        refine ⟨euc2ProdToEuc4 p,⟨p,hp,rfl⟩,?_⟩
        change F (cdx24ProdCLE (g (cdx24ProdCLE.symm (cdx24ProdCLE p)))) = y
        rwa [cdx24ProdCLE.symm_apply_apply]
    first | exact hEq.symm ▸ htor | exact hEq.symm ▸ hsub | exact hEq.symm ▸ hdisj

end
#print axioms cdx24_exists_smoothTrimmedLocalBall_prod
#print axioms cdx24_exists_smoothTrimmedLocalBall_chart
end Poincare4DModern.Core
