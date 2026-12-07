import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_28_EmbeddedMeridianSubcap4D

/-! Build a genuine smooth cap from a local regular extension, preserving exact handle germs. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open private cinfFramedDisc_of_global_smooth_l4 from
  Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private cdxS1_shrunk_framing cdxS1_shrunk_coreMap cdxS1_common_shrunk_boundary from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_18_ThinProtectedMVF4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

theorem cdxS1_cap_of_local_regular_map
    (b : FramedDiskBoundary M K) (F : Euc4 → M) (W : Set Euc4)
    (hWo : IsOpen W) (hHW : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hbij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p)))
    (hb : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (hK : Disjoint (F '' (handleToEuc4 '' (univ : Set StandardHandle))) K)
    (hOpen : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) (range b.map)) :
    ∃ E : SmoothCap4D b,
      (∀ p : StandardHandle, E.disc.extMap =ᶠ[𝓝 (handleToEuc4 p)] F) ∧
      (∀ p : StandardHandle, E.disc.framing p = F (handleToEuc4 p)) := by
  obtain ⟨G,hGcd,hGev,hGeq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hWo hHW hcd
  have hGbij (p : StandardHandle) : Bijective
      (fderiv ℝ (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) (handleToEuc4 p)) := by
    rw [hGeq p]
    have hev : (chartAt Euc4 (F (handleToEuc4 p)) ∘ G) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) :=
      (hGev _ ⟨p,mem_univ _,rfl⟩).fun_comp _
    rw [hev.fderiv_eq]
    exact hbij p
  let E : SmoothCap4D b := {
    disc := cinfFramedDisc_of_global_smooth_l4 b G hGcd (fun p => (hGeq p.1).trans (hb p))
      (hK.mono_left (by rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩; exact ⟨_,⟨p,mem_univ _,rfl⟩,(hGeq p).symm⟩)) hGbij
    bij_fderiv := hGbij
    open_disj_bdy := hOpen.mono_left (by
      rintro _ ⟨p,hp,rfl⟩; exact ⟨_,⟨p,hp,rfl⟩,(hGeq p).symm⟩) }
  exact ⟨E,fun p => hGev _ ⟨p,mem_univ _,rfl⟩,hGeq⟩

/-- A common arbitrary positive normal shrink of the meridian and its
complement keeps the common attaching boundary, all core maps, and all
balanced intersection data. -/
theorem cdxS1_normal_shrink_pair
    (orient : SmoothOrientation4D M) {b : FramedDiskBoundary M K}
    (C D : SmoothCap4D b) (hC : Injective C.disc.framing)
    (hDisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hSign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hNt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D.disc.core x = D.disc.core y →
      D.disc.core x ≠ D.disc.core z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (b' : FramedDiskBoundary M K) (C' D' : SmoothCap4D b'),
      (∀ z, C'.disc.extMap z = C.disc.extMap (scaleV4D ρ z)) ∧
      (∀ z, D'.disc.extMap z = D.disc.extMap (scaleV4D ρ z)) ∧
      (∀ p : StandardHandle, C'.disc.framing p =
        C.disc.framing (cdxS1_scaleHandle 1 ρ (by norm_num) (by rwa [abs_of_pos hρ]) p)) ∧
      Injective C'.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range D'.disc.framing ⊆ range D.disc.framing ∧
      Disjoint (D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D'.disc.core x = D'.disc.core y →
        D'.disc.core x ≠ D'.disc.core z) ∧
      discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc ∧
      range b'.map ⊆ range b.map := by
  classical
  obtain ⟨bC,C',hCe,hCf,hi,hCr⟩ := cdxS1_embedded_subcap C hC
    (s := 1) (t := ρ) (by norm_num) (by rwa [abs_of_pos hρ]) one_ne_zero hρ.ne'
  obtain ⟨bD,D',hDe,hDf,hDc,hDr⟩ := sub1BC05A_shrink_normal_smoothCap D hρ hρ1
  have hCe' (z : Euc4) : C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)) := by
    rw [hCe]; simp [cdxS1_scaleBox]
  have hb := cdxS1_common_shrunk_boundary C D C' D' hρ hρ1 hCe' hDe
  subst bD
  have hDm := cdxS1_shrunk_coreMap D D' hDe
  have hBal : discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    change (let core := discCoreMap4D D'.disc; if h : (orderedDPSet4D core).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core core p.1 p.2) / 2 else 0) =
      (let core := discCoreMap4D D.disc; if h : (orderedDPSet4D core).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core core p.1 p.2) / 2 else 0)
    rw [hDm]
  have hDf' (p : StandardHandle) : D'.disc.framing p =
      D.disc.framing (cdxS1_scaleHandle 1 ρ (by norm_num) (by rwa [abs_of_pos hρ]) p) := by
    rw [hDf,← D.disc.extMap_eq]
    congr 1
    simp [cdxS1_scaleHandle,handleToEuc4]
  refine ⟨bC,C',D',hCe',hDe,hCf,hi,hCr,hDr,hDisj.mono ?_ ?_,?_,?_,?_,hBal,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [hDf']
    exact ⟨_,by simpa [cdxS1_scaleHandle] using hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [hCf]
    exact ⟨_,by simpa [cdxS1_scaleHandle] using hp,rfl⟩
  · intro x y hne he
    rw [hDm]; exact hSign x y hne (by simpa only [hDc] using he)
  · simpa only [hDc] using hFin
  · intro x y z hxy hxz hyz he
    simpa only [hDc] using hNt x y z hxy hxz hyz (by simpa only [hDc] using he)
  · rintro _ ⟨p,rfl⟩
    let q : attachingRegion := ⟨cdxS1_scaleHandle 1 ρ (by norm_num) (by rwa [abs_of_pos hρ]) p.1,
      by
        change (1 : ℝ) • p.1.1.1 ∈ sphere (0 : Euc2) 1
        rw [one_smul]
        exact p.2⟩
    exact ⟨q,by rw [← C.disc.agrees_boundary q,← C'.disc.agrees_boundary p,hCf]⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_cap_of_local_regular_map
#print axioms Poincare4DModern.Core.cdxS1_normal_shrink_pair
