import DGPBasic
import H1I3MarkedAnnulusSmallerShell
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp [Complex.finrank_real_complex]⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

def thin_marked_annulus (M : OriginalMarkedAnnulus E K) {v : ℝ}
    (hv : M.r ≤ v) (hv₁ : v < 1) : OriginalMarkedAnnulus E K := by
  let j : C(CollarAnnulus v,CollarAnnulus M.r) :=
    ⟨fun z => ⟨z.val,hv.trans z.property.1,z.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  have hj : IsEmbedding j := by
    have h : (Subtype.val : CollarAnnulus M.r → ℂ) ∘ j = Subtype.val := rfl
    exact (IsEmbedding.of_comp (g := (Subtype.val : CollarAnnulus M.r → ℂ))
      j.continuous continuous_subtype_val (h.symm ▸ IsEmbedding.subtypeVal))
  have hSmall := M.smaller_shell hv hv₁
  refine ⟨v,M.r_pos.trans_le hv,hv₁,M.collar.comp j,M.embedding.comp hj,M.read,
    ?_,hSmall.1,hSmall.2,?_,?_,?_,?_⟩
  · intro z
    exact M.restrict_read (j z)
  · intro z; exact M.band (j z)
  · intro z hz; exact M.interior (j z) hz
  · intro z; exact M.boundary z
  · intro z hz
    obtain ⟨a,ha,hd⟩ := M.inward z hz
    exact ⟨a,ha,hd.mono (Icc_subset_Icc_right (sub_le_sub_left hv 1))⟩

/-- A finite width exists because the locus of bad scalar jets on the old
closed shell is compact and disjoint from the unit circle. -/
theorem thin_shell_of_regular_boundary {g : ℂ → ℝ} {r c : ℝ}
    (hr : 0 < r) (hr₁ : r < 1)
    (hg : ContDiffOn ℝ 1 g (DGP.shell ℂ r))
    (hBoundary : ∀ z ∈ sphere (0 : ℂ) 1, g z = c →
      fderivWithin ℝ g (DGP.shell ℂ r) z ≠ 0) :
    ∃ v, r ≤ v ∧ v < 1 ∧ ∀ z ∈ DGP.shell ℂ v, g z = c →
      fderivWithin ℝ g (DGP.shell ℂ r) z ≠ 0 := by
  let S := DGP.shell ℂ r
  have hCompact : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)) inter_subset_left
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  let Δ (z : S) := fderivWithin ℝ g S z.val
  have hΔ : Continuous Δ := continuousOn_iff_continuous_domRestrict.mp
    (hg.continuousOn_fderivWithin (DGP.shell_uniqueDiffOn hr hr₁) (by norm_num))
  let B : Set S := ((fun z : S => g z.val) ⁻¹' {c}) ∩ Δ ⁻¹' {0}
  have hB : IsCompact B := ((isClosed_singleton.preimage
    (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)).inter
    (isClosed_singleton.preimage hΔ)).isCompact
  by_cases hEmpty : B.Nonempty
  · obtain ⟨x,hx,hMax⟩ := hB.exists_isMaxOn hEmpty
      (continuous_norm.comp continuous_subtype_val).continuousOn
    have hlt : ‖x.val‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property.1) ?_
      intro he
      exact hBoundary x.val (mem_sphere_zero_iff_norm.mpr he) hx.1 hx.2
    let v := (max r ‖x.val‖ + 1)/2
    have hmax : max r ‖x.val‖ < v := by dsimp [v]; linarith [max_lt hr₁ hlt]
    have hv : r ≤ v := (le_max_left _ _).trans hmax.le
    refine ⟨v,hv,by dsimp [v]; linarith [max_lt hr₁ hlt],?_⟩
    intro z hz heq hDer
    let y : S := ⟨z,hz.1,hv.trans hz.2⟩
    have hy : y ∈ B := ⟨heq,hDer⟩
    have hn : ‖z‖ ≤ ‖x.val‖ := hMax hy
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hmax)) (hz.2.trans hn)
  · refine ⟨r,le_rfl,hr₁,?_⟩
    intro z hz hZ hDer
    exact hEmpty ⟨⟨z,hz⟩,hZ,hDer⟩

/-- Thin the actual marked annulus while retaining its literal cap circle,
band, and read wherever the thinner annulus is defined. -/
theorem admit_actual_marked_annulus_of_boundary_regular
    (M : OriginalMarkedAnnulus E K)
    (hBoundary : ∀ z : Circle, N.ρ (diskBoundaryRead E K z) = N.c →
      mfderiv (𝓡 1) 𝓘(ℝ) (N.ρ ∘ diskBoundaryRead E K) z ≠ 0) :
    ∃ M' : OriginalMarkedAnnulus E K, M.r ≤ M'.r ∧ M'.read = M.read ∧ AdmittedCollar M' := by
  let d := openSubtypePartialDiffeomorph (𝓘(ℝ,ℂ)) puncturedComplex ⟨⟨1,one_ne_zero⟩⟩
  let g := (N.ρ ∘ M.read) ∘ d.symm
  let S := DGP.shell ℂ M.r
  have hMem {z : ℂ} (hz : z ∈ S) : z ∈ puncturedComplex :=
    norm_pos_iff.mp (M.r_pos.trans_le hz.2)
  have hd {z : ℂ} (hz : z ∈ S) : z ∈ d.target := by
    rw [openSubtypePartialDiffeomorph_target]
    exact hMem hz
  have hdEq {z : ℂ} (hz : z ∈ S) : d.symm z = ⟨z,hMem hz⟩ :=
    openSubtypePartialDiffeomorph_symm_apply (𝓘(ℝ,ℂ)) puncturedComplex ⟨⟨1,one_ne_zero⟩⟩ (hMem hz)
  have hdMap : MapsTo d.symm S (puncturedShell M.r) := by
    intro z hz
    rw [hdEq hz]
    exact ⟨hz.2,mem_closedBall_zero_iff.mp hz.1⟩
  have hgs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ g S :=
    (N.smooth.comp_contMDiffOn M.smooth).comp (d.symm.contMDiffOn.mono (fun _ hz => hd hz)) hdMap
  have hg := contMDiffOn_iff_contDiffOn.mp hgs
  have hMapC : MapsTo (fun z : Circle => (z:ℂ)) univ S := by
    intro z _
    have h₁ := Circle.norm_coe z
    refine ⟨mem_closedBall_zero_iff.mpr h₁.le,?_⟩
    change M.r ≤ ‖(z:ℂ)‖
    rw [h₁]; exact M.r_lt_one.le
  have hRead : g ∘ (fun z : Circle => (z:ℂ)) = N.ρ ∘ diskBoundaryRead E K := by
    funext z
    have hz : (z : ℂ) ∈ S := hMapC (mem_univ z)
    change N.ρ (M.read (d.symm (z : ℂ))) = _
    rw [hdEq hz]
    exact congrArg N.ρ ((M.restrict_read (boundaryInAnnulus M.r_lt_one.le z)).symm.trans (M.boundary z))
  have hBR : ∀ z ∈ sphere (0 : ℂ) 1, g z = N.c → fderivWithin ℝ g S z ≠ 0 := by
    intro w hw hl hD
    let z : Circle := ⟨w,hw⟩
    have hzS := hMapC (mem_univ z)
    have hSmooth : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z:ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1)
    have hdSphere := hSmooth.mdifferentiableAt (x := z) (by simp)
    have h := mfderivWithin_comp z ((hgs _ hzS).mdifferentiableWithinAt (by simp))
      hdSphere.mdifferentiableWithinAt hMapC (uniqueMDiffWithinAt_univ (I := 𝓡 1))
    rw [mfderivWithin_univ,hRead,mfderivWithin_eq_fderivWithin,hD] at h
    apply hBoundary z ((congrFun hRead z).symm.trans hl)
    ext w
    have he := DFunLike.congr_fun h w
    change _ = 0 at he
    exact he
  obtain ⟨v,hv,hv₁,hGood⟩ := thin_shell_of_regular_boundary M.r_pos M.r_lt_one
    (hg.of_le (by simp)) hBR
  let M' := thin_marked_annulus M hv hv₁
  refine ⟨M',hv,rfl,?_,hBoundary⟩
  intro z hz hLevel
  have hp : z ∈ puncturedShell M.r := ⟨hv.trans hz.1,hz.2⟩
  let w : ℂ := z.val
  have hw : w ∈ S := ⟨mem_closedBall_zero_iff.mpr hp.2,hp.1⟩
  have hEs : EqOn (g ∘ (Subtype.val : puncturedComplex → ℂ)) (N.ρ ∘ M.read) (puncturedShell M.r) := by
    intro x hx
    have hxS : x.val ∈ S := ⟨mem_closedBall_zero_iff.mpr hx.2,hx.1⟩
    change N.ρ (M.read (d.symm x.val)) = N.ρ (M.read x)
    rw [hdEq hxS]
  have hL : g w = N.c := (hEs hp).trans hLevel
  have hG := hGood w ⟨hw.1,hz.1⟩ hL
  have hVal : MapsTo (Subtype.val : puncturedComplex → ℂ) (puncturedShell M.r) S :=
    fun _ hx => ⟨mem_closedBall_zero_iff.mpr hx.2,hx.1⟩
  have hU := puncturedShell_uniqueMDiff M.r_pos M.r_lt_one z hp
  have hZ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : puncturedComplex → ℂ) z :=
    (hasMFDerivAt_subtype_val (I := 𝓘(ℝ,ℂ)) puncturedComplex z).mdifferentiableAt
  have h := mfderivWithin_comp z ((hgs _ hw).mdifferentiableWithinAt (by simp))
    hZ.mdifferentiableWithinAt hVal hU
  rw [mfderivWithin_congr (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℝ)) hEs (hEs hp),
    mfderivWithin_eq_mfderiv hU hZ, mfderiv_subtype_val (I := 𝓘(ℝ,ℂ)) puncturedComplex z] at h
  have hh : mfderivWithin 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (N.ρ ∘ M.read) (puncturedShell M.r) z ≠ 0 := by
    intro he
    rw [he,mfderivWithin_eq_fderivWithin] at h
    apply hG
    exact h.symm
  have hsub : puncturedShell v ⊆ puncturedShell M.r := fun _ ht => ⟨hv.trans ht.1,ht.2⟩
  have hDiff := ((N.smooth.comp_contMDiffOn M.smooth) z hp).mdifferentiableWithinAt (by simp)
  change mfderivWithin 𝓘(ℝ,ℂ) 𝓘(ℝ) (N.ρ ∘ M.read) (puncturedShell v) z ≠ 0
  rw [hDiff.mfderivWithin_mono (puncturedShell_uniqueMDiff (M.r_pos.trans_le hv) hv₁ z hz) hsub]
  exact hh

end Poincare4D.H1.Handle.I3C
