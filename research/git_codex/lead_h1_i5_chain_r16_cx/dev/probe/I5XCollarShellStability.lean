import I5XCollarRadialJet
import DGPNativeStability
import DGPReparametrize

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem iso_rank_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {a : F → W U} {z : E} (ha : MDifferentiableAt 𝓘(ℝ,F) nativeModel a (e z))
    (hr : Injective (mfderiv 𝓘(ℝ,F) nativeModel a (e z))) :
    Injective (mfderiv 𝓘(ℝ,E) nativeModel (a ∘ e) z) := by
  have h := DGP.iso_rank_comp e (S := univ) (T := univ) (mem_univ z)
    (uniqueMDiffWithinAt_univ 𝓘(ℝ,E)) (mapsTo_univ _ _) ha.mdifferentiableWithinAt
    (by rw [mfderivWithin_univ]; exact hr)
  rwa [mfderivWithin_univ] at h

/-- Local injection and rank persist near an interior point with full rank.
The realization's native chart comparison is used in its complex disk model. -/
theorem collar_local_rank_inj {a : Disk 2 → W U} {Ω : Set (Disk 2)}
    (hΩ : IsOpen Ω) (ha : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ a Ω)
    {x : Disk 2} (hx : x ∈ Ω) (hInt : a x ∈ interiorStratum U)
    (hr : Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel a x)) :
    ∃ G : Set (Disk 2), IsOpen G ∧ x ∈ G ∧ G ⊆ Ω ∧ InjOn a G ∧
      ∀ z ∈ G, Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel a z) := by
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let Ω' : Set (ℝ × ℂ) := univ ×ˢ (e ⁻¹' Ω)
  let F : ℝ × ℂ → W U := fun y => a (e y.2)
  have hΩ' : IsOpen Ω' := isOpen_univ.prod (hΩ.preimage e.continuous)
  have hD : ContMDiff 𝓘(ℝ,ℝ × ℂ) 𝓘(ℝ,Disk 2) ∞ (fun y : ℝ × ℂ => e y.2) :=
    (DGP.iso_smooth e).comp contDiff_snd.contMDiff
  have hF : ContMDiffOn 𝓘(ℝ,ℝ × ℂ) nativeModel ∞ F Ω' :=
    ha.comp hD.contMDiffOn (fun _ hz => hz.2)
  have hx' : ((0 : ℝ),e.symm x) ∈ Ω' := ⟨mem_univ _,by change e (e.symm x) ∈ Ω; simpa⟩
  have hI' : F (0,e.symm x) ∈ interiorStratum U := by
    change a (e (e.symm x)) ∈ interiorStratum U
    simpa
  have haD (z : Disk 2) (hz : z ∈ Ω) : MDifferentiableAt 𝓘(ℝ,Disk 2) nativeModel a z :=
    ((ha z hz).contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  have hr' : Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun z => F (0,z)) (e.symm x)) := by
    apply iso_rank_at e (a := a)
    · simpa using haD x hx
    · rw [e.apply_symm_apply]; exact hr
  obtain ⟨V,r,_,hV,hrp,hVO,hJ⟩ := DGP.native_family_local_stability hΩ' hF hx' hI' hr'
  let G := e '' ball (e.symm x) r
  refine ⟨G,e.toHomeomorph.isOpenMap _ isOpen_ball,
    ⟨e.symm x,mem_ball_self hrp,e.apply_symm_apply x⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hVO (a := ((0 : ℝ),z)) ⟨hV,hz⟩).2
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ h
    exact congrArg e ((hJ 0 hV).1 hz hw h)
  · rintro _ ⟨z,hz,rfl⟩
    have hza : e z ∈ Ω := (hVO (a := ((0 : ℝ),z)) ⟨hV,hz⟩).2
    have hS := (haD (e z) hza).comp z ((DGP.iso_smooth e).mdifferentiableAt (by simp))
    have hS' : MDifferentiableAt 𝓘(ℝ,ℂ) nativeModel (a ∘ e) (e.symm (e z)) := by
      rw [e.symm_apply_apply]
      exact hS
    have hj' : Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (a ∘ e) (e.symm (e z))) := by
      rw [e.symm_apply_apply]
      exact (hJ 0 hV).2 z hz
    have h := iso_rank_at e.symm (z := e z) hS' hj' 
    have he : (a ∘ e) ∘ e.symm = a := by funext z; simp
    rwa [he] at h

theorem collar_shell_inside_open {O : Set (Disk 2)} (hO : IsOpen O)
    (hS : sphere (0 : Disk 2) 1 ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ DGP.shell (Disk 2) r ⊆ O := by
  obtain ⟨δ,hδ,hδO⟩ := (isCompact_sphere (0 : Disk 2) 1).exists_thickening_subset_open hO hS
  let s := min (δ/2) (1/2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs₁ : s ≤ 1/2 := min_le_right _ _
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨1-s,by linarith,by linarith,?_⟩
  intro z hz
  have hz₁ : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
  have hzR : 1 - s ≤ ‖z‖ := hz.2
  have hpos : 0 < ‖z‖ := by linarith
  have hn := collarDirection_mem_sphere (norm_pos_iff.mp hpos)
  apply hδO
  have hdist : dist z (collarDirection z) < δ := by
    rw [dist_eq_norm]
    have hEqZ : z - collarDirection z = (1 - ‖z‖⁻¹) • z := by
      rw [collarDirection,sub_smul,one_smul]
    have hInv : 1 ≤ ‖z‖⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hpos hz₁
    rw [hEqZ,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hInv)]
    have hEq : -(1 - ‖z‖⁻¹) * ‖z‖ = 1 - ‖z‖ := by
      rw [neg_sub,sub_mul,inv_mul_cancel₀ hpos.ne',one_mul]
    rw [hEq]
    linarith
  exact mem_thickening_iff.mpr ⟨collarDirection z,hn,by simpa [dist_comm] using hdist⟩

/-- Pairwise coincidence is excluded near the sphere by compactness and the
local injection patches. The same shrink retains rank on the whole shell. -/
theorem collar_shell_rank_inj {a : Disk 2 → W U} {Ω : Set (Disk 2)}
    (hΩ : IsOpen Ω) (ha : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ a Ω)
    (hS : sphere (0 : Disk 2) 1 ⊆ Ω)
    (hInt : a '' sphere (0 : Disk 2) 1 ⊆ interiorStratum U)
    (hInj : InjOn a (sphere (0 : Disk 2) 1))
    (hRank : ∀ z ∈ sphere (0 : Disk 2) 1, Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel a z)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ DGP.shell (Disk 2) r ⊆ Ω ∧
      InjOn a (DGP.shell (Disk 2) r) ∧
      ∀ z ∈ DGP.shell (Disk 2) r, Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel a z) := by
  classical
  let S := sphere (0 : Disk 2) 1
  choose V hV hxV hVΩ hVinj hVRank using fun z : S =>
    collar_local_rank_inj hΩ ha (hS z.property) (hInt (mem_image_of_mem _ z.property)) (hRank _ z.property)
  let O : Set (Disk 2 × Disk 2) := (Ω ×ˢ Ω) ∩
    (fun p => (a p.1,a p.2)) ⁻¹' {p | p.1 ≠ p.2}
  have hopen : IsOpen O := by
    have ho : IsOpen {p : W U × W U | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
    apply ContinuousOn.isOpen_inter_preimage _ (hΩ.prod hΩ) ho
    exact (ha.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      (ha.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))
  let D := O ∪ ⋃ z : S, V z ×ˢ V z
  have hD : IsOpen D := hopen.union (isOpen_iUnion fun z => (hV z).prod (hV z))
  have hDS : S ×ˢ S ⊆ D := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    by_cases eq : u = v
    · subst v
      exact Or.inr (mem_iUnion.mpr ⟨⟨u,hu⟩,hxV _,hxV _⟩)
    · exact Or.inl ⟨⟨hS hu,hS hv⟩,fun h => eq (hInj hu hv h)⟩
  have hK : IsCompact S := isCompact_sphere 0 1
  obtain ⟨O₁,O₂,hO₁,hO₂,hO₁S,hO₂S,hPair⟩ := generalized_tube_lemma hK hK hD hDS
  let G := (O₁ ∩ O₂) ∩ ⋃ z : S, V z
  have hG : IsOpen G := (hO₁.inter hO₂).inter (isOpen_iUnion hV)
  have hSG : S ⊆ G := fun z hz =>
    ⟨⟨hO₁S hz,hO₂S hz⟩,mem_iUnion.mpr ⟨⟨z,hz⟩,hxV _⟩⟩
  obtain ⟨r,hr,hr₁,hrG⟩ := collar_shell_inside_open hG hSG
  refine ⟨r,hr,hr₁,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hrG hz).2
    exact hVΩ w hw
  · intro u hu v hv he
    rcases hPair (show (u,v) ∈ O₁ ×ˢ O₂ from ⟨(hrG hu).1.1,(hrG hv).1.2⟩) with hd | hd
    · exact (hd.2 he).elim
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hd
      exact hVinj w hw.1 hw.2 he
  · intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hrG hz).2
    exact hVRank w z hw

end Poincare4D.H1.Handle.I5X
