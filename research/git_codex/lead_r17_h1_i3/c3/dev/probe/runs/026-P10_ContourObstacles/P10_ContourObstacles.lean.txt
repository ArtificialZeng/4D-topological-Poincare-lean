import I3WIsolatedHalf
import I5XCircleAvoidTrack
import I3CActualContourArcs

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Covering interior contour fragments by smooth 1-periodic obstacle curves -/

private theorem lift_interior_smooth {g : ℝ → W U} (hg : ContMDiff 𝓘(ℝ) nativeModel ∞ g)
    (hIn : ∀ t, g t ∈ interiorStratum U) :
    ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞
      (fun t => (⟨g t, by
        change g t ∈ nativeModel.interior (W U)
        rw [← I3Middle.physical_interior_native]; exact hIn t⟩ : I5CollarInterior U)) := by
  obtain ⟨a, ha, hEq⟩ := smooth_intrinsic_circle_read hg hIn
  have hFun : (fun t => (⟨g t, by
      change g t ∈ nativeModel.interior (W U)
      rw [← I3Middle.physical_interior_native]; exact hIn t⟩ : I5CollarInterior U)) = a :=
    funext fun t => Subtype.ext (hEq t).symm
  rwa [hFun]

/-- Any compact subset `K ⊆ interiorStratum U` intersected with the image of a single
regular-level component of a smooth disk `G` is covered by finitely many smooth 1-periodic
curves in `I5CollarInterior U`. -/
theorem cover_component_in_compact_interior {B V X : Set (W U)} {N : NeatFrontier U X}
    {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    {s : Side} (M : ExchangeBoundaryMark N s G.read)
    {K : Set (W U)} (hK : IsCompact K) (hKI : K ⊆ interiorStratum U)
    {p : Disk 2} (hp : p ∈ diskFrontierPreimage N G.read) :
    ∃ (k : ℕ) (γ : Fin k → ℝ → I5CollarInterior U),
      (∀ j, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ (γ j)) ∧
      (∀ j, Periodic (γ j) 1) ∧
      (G.read '' connectedComponentIn (diskFrontierPreimage N G.read) p) ∩ K ⊆
        ⋃ j, Subtype.val '' range (γ j) := by
  classical
  let f := N.ρ ∘ G.read
  have hf : ContDiffOn ℝ ∞ f cutDisk :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn G.smooth)
  have hInt (z : Disk 2) (hz : z ∈ cutBall) (hL : f z = N.c) : fderiv ℝ f z ≠ 0 := by
    have h := G.regular _ (ball_subset_closedBall hz) hL
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at h
  obtain ⟨a, ha, hCenter⟩ := choose_reflected_disk_center (f := f) (c := N.c)
    (hInt 0 (mem_ball_self one_pos))
  let φ := reflectedDisk a
  let g := f ∘ φ
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hf.comp (reflectedDisk_smooth a).contDiffOn (reflectedDisk_maps ha))
  have hReg (z : Disk 2) (hz : g z = N.c) : fderiv ℝ g z ≠ 0 :=
    reflected_level_regular hf hInt (fun _ hR hL => actual_contour_tangential_derivative M hf hR hL) ha z hz
  have hRad (z : Disk 2) (hz : ‖z‖ = 1) (_ : g z = N.c) : fderiv ℝ g z z = 0 :=
    reflected_level_radial_kernel hf ha hz
  let F := {z | g z = N.c}
  have hF : IsCompact F := reflected_level_compact hf.continuousOn ha hCenter
  obtain ⟨p', hp'D, hp'Eq⟩ := (reflectedDisk_disk_bijOn ha).surjOn hp.1
  have hp'F : p' ∈ F := by change f (reflectedDisk a p') = N.c; rw [hp'Eq]; exact hp.2
  obtain ⟨α, hαS, hαP, _, hαR, _⟩ := regular_level_periodic_read hg hReg hRad hF hp'F
  let ψ : ℝ → Disk 2 := φ ∘ α
  have hψS : ContDiff ℝ ∞ ψ := (reflectedDisk_smooth a).comp hαS
  have hψMap : ∀ t, ψ t ∈ cutDisk := fun t => reflectedDisk_maps ha (mem_univ _)
  have hψP : Periodic ψ 1 := hαP.comp φ
  have hCov : connectedComponentIn (diskFrontierPreimage N G.read) p ⊆ range ψ := by
    let Z := diskFrontierPreimage N G.read
    let Y := F ∩ cutDisk
    have hp'Y : p' ∈ Y := ⟨hp'F, hp'D⟩
    have hYMap : MapsTo φ Y Z := fun z hz => ⟨reflectedDisk_maps ha (mem_univ z), hz.1⟩
    have hBij : BijOn φ Y Z := by
      have hB := reflectedDisk_disk_bijOn ha
      refine ⟨hYMap, hB.injOn.mono inter_subset_right, fun z hz => ?_⟩
      obtain ⟨w, hw, he⟩ := hB.surjOn hz.1
      exact ⟨w, ⟨by change f (reflectedDisk a w) = N.c; rw [he]; exact hz.2, hw⟩, he⟩
    let k (z : Y) : Z := ⟨φ z.val, hYMap z.property⟩
    have hKc : Continuous k :=
      ((reflectedDisk_smooth a).continuous.comp continuous_subtype_val).subtype_mk _
    have hKi : Injective k := fun x y h =>
      Subtype.ext (hBij.injOn x.property y.property (congrArg Subtype.val h))
    have hKs : Surjective k := fun z => by
      obtain ⟨w, hw, he⟩ := hBij.surjOn z.property; exact ⟨⟨w, hw⟩, Subtype.ext he⟩
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp (hF.inter_right isClosed_closedBall)
    let kH : Y ≃ₜ Z := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hKi, hKs⟩) hKc
    have hC : φ '' connectedComponentIn Y p' = connectedComponentIn Z p := by
      have he := kH.image_connectedComponentIn (s := (univ : Set Y)) (mem_univ ⟨p', hp'Y⟩)
      have hKp : kH ⟨p', hp'Y⟩ = ⟨p, hp⟩ := Subtype.ext hp'Eq
      rw [connectedComponentIn_univ, image_univ, kH.surjective.range_eq, connectedComponentIn_univ, hKp] at he
      rw [connectedComponentIn_eq_image hp'Y, connectedComponentIn_eq_image hp, image_image, ← he, image_image]
      rfl
    rw [← hC]
    rintro _ ⟨w, hw, rfl⟩
    have hwF : w ∈ connectedComponentIn F p' := connectedComponentIn_mono p' inter_subset_left hw
    obtain ⟨t, ht⟩ := hαR.symm ▸ hwF
    exact ⟨t, congrArg φ ht⟩
  let h : ℝ → W U := G.read ∘ ψ
  have hCont : Continuous h := G.smooth.continuousOn.comp_continuous hψS.continuous hψMap
  have hS : ContMDiff 𝓘(ℝ) nativeModel ∞ h :=
    contMDiffOn_univ.mp (G.smooth.comp hψS.contMDiff.contMDiffOn (fun t _ => hψMap t))
  let T_in : Set ℝ := h ⁻¹' interiorStratum U
  have hOpen : IsOpen T_in := DGP.interior_open.preimage hCont
  let T_K : Set ℝ := Icc (0 : ℝ) 1 ∩ h ⁻¹' K
  have hComp : IsCompact T_K := isCompact_Icc.inter_right (hK.isClosed.preimage hCont)
  have hTKSub : T_K ⊆ T_in := fun t ht => hKI ht.2
  have hBall (t : T_K) : ∃ δ : ℝ, 0 < δ ∧ Icc (t.val - δ) (t.val + δ) ⊆ T_in := by
    obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp hOpen t.val (hTKSub t.property)
    refine ⟨ε / 2, half_pos hε, fun u hu => hSub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  choose δ hδpos hδsub using hBall
  obtain ⟨J, hJ⟩ := hComp.elim_finite_subcover (fun t : T_K => Ioo (t.val - δ t) (t.val + δ t))
    (fun _ => isOpen_Ioo) (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, by constructor <;> linarith [hδpos ⟨t, ht⟩]⟩)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let w (j : Fin (Fintype.card J)) (u : ℝ) : ℝ :=
    (e j).val.val + δ (e j).val * Real.sin (2 * Real.pi * u)
  have hwS (j : Fin (Fintype.card J)) : ContDiff ℝ ∞ (w j) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hwP (j : Fin (Fintype.card J)) : Periodic (w j) 1 := fun u => by
    dsimp [w]
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hwIn (j : Fin (Fintype.card J)) (u : ℝ) : h (w j u) ∈ interiorStratum U := by
    apply hδsub (e j).val
    have hsin := Real.sin_mem_Icc (2 * Real.pi * u)
    have hdp := (hδpos (e j).val).le
    exact ⟨by nlinarith [hsin.1], by nlinarith [hsin.2]⟩
  let γ (j : Fin (Fintype.card J)) (u : ℝ) : I5CollarInterior U :=
    ⟨h (w j u), by
      change h (w j u) ∈ nativeModel.interior (W U)
      rw [← I3Middle.physical_interior_native]; exact hwIn j u⟩
  refine ⟨Fintype.card J, γ,
    fun j => lift_interior_smooth (hS.comp (hwS j).contMDiff) (hwIn j),
    fun j u => Subtype.ext (congrArg h (hwP j u)), ?_⟩
  rintro x ⟨⟨z, hz, rfl⟩, hxK⟩
  obtain ⟨t₀, ht₀⟩ := hCov hz
  let t : ℝ := Int.fract t₀
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t₀, (Int.fract_lt_one t₀).le⟩
  have hht : h t = G.read z := by
    have hPer : Periodic h 1 := hψP.comp G.read
    have h1 : h (t + (⌊t₀⌋ : ℤ)) = h t := by simpa using hPer.int_mul ⌊t₀⌋ t
    have h2 : t + (⌊t₀⌋ : ℤ) = t₀ := by dsimp [t]; rw [Int.fract]; ring
    rw [← h1, h2]; exact congrArg G.read ht₀
  have htTK : t ∈ T_K := ⟨ht01, by change h t ∈ K; rw [hht]; exact hxK⟩
  have hMem := hJ htTK
  simp only [mem_iUnion] at hMem
  obtain ⟨i, hi, hti⟩ := hMem
  let j := e.symm ⟨i, hi⟩
  have hEj : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hDiff : (t - i.val) / δ i ∈ Icc (-1 : ℝ) 1 := by
    have hdp := hδpos i
    rw [mem_Icc, le_div_iff₀ hdp, div_le_iff₀ hdp]
    exact ⟨by linarith [hti.1], by linarith [hti.2]⟩
  let u : ℝ := Real.arcsin ((t - i.val) / δ i) / (2 * Real.pi)
  have hwu : w j u = t := by
    dsimp [w, u]
    rw [hEj, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0),
      Real.sin_arcsin hDiff.1 hDiff.2, mul_div_cancel₀ _ (hδpos i).ne']
    ring
  exact mem_iUnion.mpr ⟨j, ⟨γ j u, mem_range_self u, by change h (w j u) = G.read z; rw [hwu, hht]⟩⟩

/-- Cover ALL surviving contours of an `ExchangeState` (all contours on disks `j ≠ C.i` and
all contours of disk `C.i` other than `range C.curved`) intersected with a compact
`K ⊆ interiorStratum U` by a single finite family of smooth 1-periodic curves in `I5CollarInterior U`. -/
theorem cover_surviving_contours_in_compact_interior {B X : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry)
    {K : Set (W U)} (hK : IsCompact K) (hKI : K ⊆ interiorStratum U) :
    ∃ (k : ℕ) (γ : Fin k → ℝ → I5CollarInterior U),
      (∀ r, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ (γ r)) ∧
      (∀ r, Periodic (γ r) 1) ∧
      ((⋃ j : {j : Fin S.geometry.presentation.count // j ≠ C.i},
          (S.geometry.disk j.val).read '' diskFrontierPreimage N (S.geometry.disk j.val).read) ∪
        ((S.geometry.disk C.i).read ''
          (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))) ∩ K ⊆
        ⋃ r, Subtype.val '' range (γ r) := by
  classical
  have : Finite S.geometry.Components := S.finite_contours
  let _ : Fintype S.geometry.Components := Fintype.ofFinite _
  have hOne (c : S.geometry.Components) :
      ∃ (m : ℕ) (α : Fin m → ℝ → I5CollarInterior U),
        (∀ r, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ (α r)) ∧
        (∀ r, Periodic (α r) 1) ∧
        ((S.geometry.disk c.1).read '' c.2.val) ∩ K ⊆ ⋃ r, Subtype.val '' range (α r) := by
    obtain ⟨p, hp, hc⟩ := c.2.property
    simpa only [hc] using cover_component_in_compact_interior (S.geometry.disk c.1)
      (S.geometry.boundary c.1) hK hKI hp
  choose m α hαS hαP hαCov using hOne
  let idx := Σ c : S.geometry.Components, Fin (m c)
  let _ : Fintype idx := inferInstance
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  let β : idx → ℝ → I5CollarInterior U := fun p => α p.1 p.2
  refine ⟨Fintype.card idx, fun r => β (e r),
    fun r => hαS (e r).1 (e r).2, fun r => hαP (e r).1 (e r).2, ?_⟩
  rintro x ⟨hObs, hxK⟩
  have hMemComp : ∃ c : S.geometry.Components, x ∈ (S.geometry.disk c.1).read '' c.2.val := by
    rcases hObs with hOther | hSelf
    · obtain ⟨⟨j, _⟩, ⟨z, hz, rfl⟩⟩ := mem_iUnion.mp hOther
      exact ⟨⟨j, ⟨connectedComponentIn (diskFrontierPreimage N (S.geometry.disk j).read) z, z, hz, rfl⟩⟩,
        ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
    · obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hSelf
      exact ⟨⟨C.i, ⟨connectedComponentIn (diskFrontierPreimage N (S.geometry.disk C.i).read) z, z, hz, rfl⟩⟩,
        ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
  obtain ⟨c, hxc⟩ := hMemComp
  obtain ⟨u, hu⟩ := mem_iUnion.mp (hαCov c ⟨hxc, hxK⟩)
  refine mem_iUnion.mpr ⟨e.symm ⟨c, u⟩, ?_⟩
  dsimp only
  rw [e.apply_symm_apply ⟨c, u⟩]
  exact hu

end Poincare4D.H1.Handle.I3W
