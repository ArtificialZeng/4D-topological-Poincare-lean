import Poincare4D.FlatCellHeightCollar
import Poincare4D.CellMoves
import DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies

/-!
Actual ambient straightening of a parameterized flat cell in an already standard
sphere. The two-cell proof below refines the parameter-preserving construction
in DifferentialGeometry.Topology.twisted_sphere_homeomorph, retaining its point
formula rather than merely its Nonempty conclusion. Boundary correction is the
proved Alexander extension, and continuity is proved by closed pasting.
-/

noncomputable section

namespace Poincare4D.FlatSphereStraightening

open Set Metric _root_.Topology
open DifferentialGeometry.Topology

/-- Glue two actual closed cells with their shared boundary, preserving the
entire first-cell parameterization in the resulting sphere homeomorphism. -/
theorem exists_two_cell_straightening {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {e₀ e₁ : Disk (m + 1) → X} (h₀ : IsClosedEmbedding e₀) (h₁ : IsClosedEmbedding e₁)
    (hcover : range e₀ ∪ range e₁ = univ)
    (hinter : range e₀ ∩ range e₁ = e₀ '' diskSphere (m + 1))
    (hbdry : e₀ '' diskSphere (m + 1) = e₁ '' diskSphere (m + 1)) :
    ∃ H : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ∀ d, H (e₀ d) = lowerHemisphere m d := by
  classical
  have : CompactSpace X := by
    rw [← isCompact_univ_iff, ← hcover]
    exact (isCompact_range h₀.continuous).union (isCompact_range h₁.continuous)
  let φ₀ : diskSphere (m + 1) ≃ₜ (e₀ '' diskSphere (m + 1) : Set X) :=
    h₀.isEmbedding.homeomorphImage (diskSphere (m + 1))
  let φ₁ : diskSphere (m + 1) ≃ₜ (e₁ '' diskSphere (m + 1) : Set X) :=
    h₁.isEmbedding.homeomorphImage (diskSphere (m + 1))
  let ψ : diskSphere (m + 1) ≃ₜ diskSphere (m + 1) :=
    φ₀.trans ((Homeomorph.setCongr hbdry).trans φ₁.symm)
  have hψ : ∀ s : diskSphere (m + 1), e₁ (ψ s) = e₀ s := by
    intro s
    have h1 : ∀ t : diskSphere (m + 1), (φ₁ t : X) = e₁ t := fun t => rfl
    have h0 : ∀ t : diskSphere (m + 1), (φ₀ t : X) = e₀ t := fun t => rfl
    rw [← h1, ← h0]
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  let D := diskSphereHomeomorph (m + 1)
  let h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := D.symm.trans (ψ.trans D)
  obtain ⟨G, hG⟩ := alexander_trick h.symm
  have hGψ : ∀ t : diskSphere (m + 1), G (t : Disk (m + 1)) = (ψ.symm t : Disk (m + 1)) := by
    intro t
    have hD : ∀ u : diskSphere (m + 1), ((D u : EuclideanSpace ℝ (Fin (m + 1)))) =
      ((u : Disk (m + 1)) : EuclideanSpace ℝ (Fin (m + 1))) := fun u => rfl
    have ht : (t : Disk (m + 1)) = ⟨D t, sphere_subset_closedBall (D t).2⟩ := Subtype.ext rfl
    rw [ht, hG (D t)]
    apply Subtype.ext
    change ((h.symm (D t) : EuclideanSpace ℝ (Fin (m + 1)))) = _
    have : h.symm (D t) = D (ψ.symm t) := by
      simp only [h, Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]
    rw [this, hD]
  have hGψ' : ∀ t : diskSphere (m + 1), G (ψ t : Disk (m + 1)) = (t : Disk (m + 1)) := by
    intro t
    rw [hGψ, Homeomorph.symm_apply_apply]
  let E₀ : Disk (m + 1) ≃ₜ range e₀ := h₀.isEmbedding.toHomeomorph
  let E₁ : Disk (m + 1) ≃ₜ range e₁ := h₁.isEmbedding.toHomeomorph
  have hmem₁ : ∀ x : X, x ∉ range e₀ → x ∈ range e₁ := by
    intro x hx
    have : x ∈ range e₀ ∪ range e₁ := by rw [hcover]; exact mem_univ x
    exact this.resolve_left hx
  let F : X → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := fun x =>
    if hx : x ∈ range e₀ then lowerHemisphere m (E₀.symm ⟨x, hx⟩)
    else upperHemisphere m (G (E₁.symm ⟨x, hmem₁ x hx⟩))
  have hE₀ : ∀ (d : Disk (m + 1)) (hx : e₀ d ∈ range e₀), E₀.symm ⟨e₀ d, hx⟩ = d := by
    intro d hx
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext rfl
  have hE₁ : ∀ (d : Disk (m + 1)) (hx : e₁ d ∈ range e₁), E₁.symm ⟨e₁ d, hx⟩ = d := by
    intro d hx
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext rfl
  have hF₀ : ∀ (x : X) (hx : x ∈ range e₀), F x = lowerHemisphere m (E₀.symm ⟨x, hx⟩) := by
    intro x hx
    simp only [F, dite_eq_left hx]
  have hF₁ : ∀ (x : X) (hx : x ∈ range e₁), F x = upperHemisphere m (G (E₁.symm ⟨x, hx⟩)) := by
    intro x hx
    by_cases hx₀ : x ∈ range e₀
    · rw [hF₀ x hx₀]
      have hx' : x ∈ e₀ '' diskSphere (m + 1) := by rw [← hinter]; exact ⟨hx₀, hx⟩
      obtain ⟨s, hs, rfl⟩ := hx'
      rw [hE₀ s hx₀]
      have : e₀ s = e₁ (ψ ⟨s, hs⟩) := (hψ ⟨s, hs⟩).symm
      have h2 : E₁.symm ⟨e₀ s, hx⟩ = (ψ ⟨s, hs⟩ : Disk (m + 1)) := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext this
      rw [h2, hGψ']
      exact (lowerHemisphere_eq_upperHemisphere_iff m s s).mpr ⟨rfl, hs⟩
    · simp only [F, dite_eq_right hx₀]
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h₀.isClosed_range h₁.isClosed_range
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (range e₀).domRestrict F = fun y => lowerHemisphere m (E₀.symm y) := by
        funext y
        rw [Set.domRestrict_apply, hF₀ y y.2]
      rw [this]
      exact (continuous_lowerHemisphere m).comp E₀.symm.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (range e₁).domRestrict F = fun y => upperHemisphere m (G (E₁.symm y)) := by
        funext y
        rw [Set.domRestrict_apply, hF₁ y y.2]
      rw [this]
      exact (continuous_upperHemisphere m).comp (G.continuous.comp E₁.symm.continuous)
  have hinj₀ : ∀ x y : X, x ∈ range e₀ → y ∈ range e₀ → F x = F y → x = y := by
    intro x y hx hy hxy
    rw [hF₀ x hx, hF₀ y hy] at hxy
    have := E₀.symm.injective (lowerHemisphere_injective m hxy)
    exact congrArg Subtype.val this
  have hinj₁ : ∀ x y : X, x ∈ range e₁ → y ∈ range e₁ → F x = F y → x = y := by
    intro x y hx hy hxy
    rw [hF₁ x hx, hF₁ y hy] at hxy
    have := E₁.symm.injective (G.injective (upperHemisphere_injective m hxy))
    exact congrArg Subtype.val this
  have hmixed : ∀ x y : X, x ∈ range e₀ → y ∉ range e₀ → F x = F y → x ∈ range e₁ := by
    intro x y hx hy hxy
    rw [hF₀ x hx] at hxy
    simp only [F, dite_eq_right hy] at hxy
    obtain ⟨-, hs⟩ := (lowerHemisphere_eq_upperHemisphere_iff m _ _).mp hxy
    have : x ∈ e₀ '' diskSphere (m + 1) := ⟨E₀.symm ⟨x, hx⟩, hs, by
      have := congrArg Subtype.val (E₀.apply_symm_apply ⟨x, hx⟩)
      exact this⟩
    rw [← hinter] at this
    exact this.2
  have hinj : Function.Injective F := by
    intro x y hxy
    by_cases hx₀ : x ∈ range e₀
    · by_cases hy₀ : y ∈ range e₀
      · exact hinj₀ x y hx₀ hy₀ hxy
      · exact hinj₁ x y (hmixed x y hx₀ hy₀ hxy) (hmem₁ y hy₀) hxy
    · by_cases hy₀ : y ∈ range e₀
      · exact hinj₁ x y (hmem₁ x hx₀) (hmixed y x hy₀ hx₀ hxy.symm) hxy
      · exact hinj₁ x y (hmem₁ x hx₀) (hmem₁ y hy₀) hxy
  have hsurj : Function.Surjective F := by
    intro z
    have hz : z ∈ range (lowerHemisphere m) ∪ range (upperHemisphere m) := by
      rw [range_lowerHemisphere_union_range_upperHemisphere]; exact mem_univ z
    rcases hz with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · refine ⟨e₀ d, ?_⟩
      rw [hF₀ (e₀ d) (mem_range_self d), hE₀]
    · refine ⟨e₁ (G.symm d), ?_⟩
      rw [hF₁ (e₁ (G.symm d)) (mem_range_self _), hE₁, Homeomorph.apply_symm_apply]
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF, ?_⟩
  intro d
  change F (e₀ d) = lowerHemisphere m d
  rw [hF₀ (e₀ d) (mem_range_self d), hE₀]


/-- An arbitrary actual whole-chart flat four-cell in the standard four-sphere
can be straightened by an ambient homeomorphism, preserving its full given
closed-ball parameterization. The complementary cell is constructed by Brown's
height-collar Schoenflies theorem, not assumed. -/
theorem exists_flat_four_cell_straightening
    {φ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsOpenEmbedding φ) :
    ∃ H : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      ∀ d : Disk 4, H (φ d.1) = lowerHemisphere 3 d := by
  obtain ⟨t, ht, Φ, hΦ, hside, hzero⟩ :=
    FlatCellHeightCollar.exists_flatCell_height_collar hφ
  obtain ⟨_, e₁, h₁, h₁range, h₁boundary⟩ := exists_side_disks_of_height_collar
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) t ht Φ hΦ
  let e₀ : Disk 4 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := φ ∘ Subtype.val
  have h₀ : IsClosedEmbedding e₀ :=
    (hφ.continuous.comp continuous_subtype_val).isClosedEmbedding
      (hφ.injective.comp Subtype.val_injective)
  have h₀range : range e₀ = φ '' closedBall 0 1 := by
    change range (φ ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_coe]
  have h₀boundary : e₀ '' diskSphere 4 = φ '' sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.1, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨⟨d, sphere_subset_closedBall hd⟩, hd, rfl⟩
  have hcover : range e₀ ∪ range e₁ = univ := by
    rw [h₀range, ← hside, h₁range]
    ext z
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total (t z) 0
  have hinter : range e₀ ∩ range e₁ = e₀ '' diskSphere 4 := by
    rw [h₀range, ← hside, h₁range, h₀boundary, ← hzero]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact le_antisymm_iff.symm
  have hboundary : e₀ '' diskSphere 4 = e₁ '' diskSphere 4 := by
    rw [h₀boundary, h₁boundary, hzero]
  exact exists_two_cell_straightening h₀ h₁ hcover hinter hboundary

/-- The ambient straightening sends the actual cell and its actual boundary
onto the round lower hemisphere and its equator, respectively. -/
theorem exists_flat_four_cell_straightening_with_images
    {φ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsOpenEmbedding φ) :
    ∃ H : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      (∀ d : Disk 4, H (φ d.1) = lowerHemisphere 3 d) ∧
      H '' (φ '' closedBall 0 1) = lowerClosedHemisphere 3 ∧
      H '' (φ '' sphere 0 1) = lowerHemisphere 3 '' diskSphere 4 := by
  obtain ⟨H, hH⟩ := exists_flat_four_cell_straightening hφ
  refine ⟨H, hH, ?_, ?_⟩
  · rw [← range_lowerHemisphere_eq 3]
    ext z
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨⟨d, hd⟩, (hH ⟨d, hd⟩).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨φ d.1, ⟨d.1, d.2, rfl⟩, hH d⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      let u : Disk 4 := ⟨d, sphere_subset_closedBall hd⟩
      exact ⟨u, hd, (hH u).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨φ d.1, ⟨d.1, hd, rfl⟩, hH d⟩

/-- Stereographic coordinates scaled so that the unit closed ball is the
round lower hemisphere. -/
def roundPunctureChart : EuclideanSpace ℝ (Fin 4) →
    sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  exact (stereographic' 4 (sphereNorthPole 3)).symm ∘
    Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)

theorem isOpenEmbedding_roundPunctureChart : IsOpenEmbedding roundPunctureChart := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  exact ((stereographic' 4 (sphereNorthPole 3)).symm.isOpenEmbedding
    (by simp)).comp (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isOpenEmbedding

theorem range_roundPunctureChart : range roundPunctureChart = {sphereNorthPole 3}ᶜ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  change range ((stereographic' 4 (sphereNorthPole 3)).symm ∘
    Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)) = _
  rw [range_comp, (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).surjective.range_eq,
    image_univ]
  let f := (stereographic' 4 (sphereNorthPole 3)).symm
  have hsource : f.source = univ := by simp [f]
  calc
    range f = f '' univ := image_univ.symm
    _ = f '' f.source := by rw [hsource]
    _ = f.target := f.image_source_eq_target
    _ = {sphereNorthPole 3}ᶜ := by simp [f]

private theorem northPole_eq_single :
    (sphereNorthPole 3 : EuclideanSpace ℝ (Fin 5)) =
      EuclideanSpace.single (Fin.last 4) 1 := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa only [PiLp.single_apply, ite_true] using sphereNorthPole_last 3
  · have hne : j.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last j
    simp only [sphereNorthPole, euclidSnoc_apply_castSucc, PiLp.single_apply, ite_eq_right hne]
    rfl

/-- The unit closed ball has exactly the desired round-hemisphere image. -/
theorem roundPunctureChart_mem_lower_iff (x : EuclideanSpace ℝ (Fin 4)) :
    roundPunctureChart x ∈ lowerClosedHemisphere 3 ↔ x ∈ closedBall 0 1 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  let U : (ℝ ∙ (sphereNorthPole 3 : EuclideanSpace ℝ (Fin 5)))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 4
      (ne_zero_of_mem_unit_sphere (sphereNorthPole 3))).repr
  let w := U.symm ((2 : ℝ) • x)
  have hwlast : (w : EuclideanSpace ℝ (Fin 5)) (Fin.last 4) = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    simpa only [northPole_eq_single, EuclideanSpace.inner_single_left,
      map_one, one_mul] using h
  have hwnorm : ‖(w : EuclideanSpace ℝ (Fin 5))‖ = 2 * ‖x‖ := by
    change ‖U.symm ((2 : ℝ) • x)‖ = _
    rw [U.symm.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mem_lowerClosedHemisphere, mem_closedBall_zero_iff]
  change ((stereographic' 4 (sphereNorthPole 3)).symm ((2 : ℝ) • x) :
    EuclideanSpace ℝ (Fin 5)) (Fin.last 4) ≤ 0 ↔ ‖x‖ ≤ 1
  rw [stereographic'_symm_apply]
  change (((‖(w : EuclideanSpace ℝ (Fin 5))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) •
    (w : EuclideanSpace ℝ (Fin 5)) +
    (‖(w : EuclideanSpace ℝ (Fin 5))‖ ^ 2 + 4)⁻¹ •
      (‖(w : EuclideanSpace ℝ (Fin 5))‖ ^ 2 - 4) •
      (sphereNorthPole 3 : EuclideanSpace ℝ (Fin 5))) (Fin.last 4) ≤ 0 ↔ ‖x‖ ≤ 1)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwlast, mul_zero,
    zero_add, sphereNorthPole_last, mul_one]
  have hpos : 0 < (‖(w : EuclideanSpace ℝ (Fin 5))‖ ^ 2 + 4)⁻¹ :=
    inv_pos.mpr (by positivity)
  constructor
  · intro h
    have hnum := nonpos_of_mul_nonpos_right h hpos
    rw [hwnorm] at hnum
    nlinarith [norm_nonneg x]
  · intro h
    apply mul_nonpos_of_nonneg_of_nonpos hpos.le
    rw [hwnorm]
    nlinarith [norm_nonneg x]

theorem roundPunctureChart_image_closedBall :
    roundPunctureChart '' closedBall 0 1 = lowerClosedHemisphere 3 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (roundPunctureChart_mem_lower_iff x).mpr hx
  · intro hz
    have hznot : z ≠ sphereNorthPole 3 := by
      intro heq
      rw [heq] at hz
      have h : (1 : ℝ) ≤ 0 := by simpa only [mem_lowerClosedHemisphere,
        sphereNorthPole_last] using hz
      norm_num at h
    have hzrange : z ∈ range roundPunctureChart := by
      rw [range_roundPunctureChart]
      exact hznot
    obtain ⟨x, rfl⟩ := hzrange
    exact ⟨x, (roundPunctureChart_mem_lower_iff x).mp hz, rfl⟩

private theorem exists_full_euclidean_chart_in_open
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (p : M) {V : Set M} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding θ ∧
      θ 0 = p ∧ range θ ⊆ V := by
  let c := (chartAt (EuclideanSpace ℝ (Fin n)) p).restr V
  have hp : p ∈ c.source := by
    rw [OpenPartialHomeomorph.restr_source' _ V hV]
    exact ⟨mem_chart_source _ p, hpV⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hp)
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) := OpenPartialHomeomorph.univBall (c p) ρ
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball (c p) ρ := OpenPartialHomeomorph.univBall_target _ hρ
  let ψ := u.trans c.symm
  have hsource : ψ.source = univ := by
    ext v
    simp only [ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff, hus,
      mem_univ, true_and, mem_preimage, iff_true]
    exact hball (hut ▸ u.map_source (hus ▸ mem_univ v))
  refine ⟨ψ, ψ.isOpenEmbedding hsource, ?_, ?_⟩
  · change c.symm (OpenPartialHomeomorph.univBall (c p) ρ 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact c.left_inv hp
  · rintro _ ⟨v, rfl⟩
    have hmem : ψ v ∈ c.source :=
      c.symm.map_source (hball (hut ▸ u.map_source (hus ▸ mem_univ v)))
    rw [OpenPartialHomeomorph.restr_source' _ V hV] at hmem
    exact hmem.2

/-- An actual global puncture chart can preserve an arbitrary given flat cell
as its unit closed ball and contain any prescribed nowhere-dense set. The
puncture is moved in the complementary open hemisphere, fixing the cell. -/
theorem exists_global_puncture_chart_of_flat_four_cell
    {φ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsOpenEmbedding φ)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)} (hK : IsNowhereDense K) :
    ∃ (q : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      IsOpenEmbedding ψ ∧ range ψ = {q}ᶜ ∧
      ψ '' closedBall 0 1 = φ '' closedBall 0 1 ∧
      q ∉ K ∪ (φ '' closedBall 0 1) ∧ K ⊆ range ψ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  obtain ⟨F, _, hFcell, _⟩ := exists_flat_four_cell_straightening_with_images hφ
  let K₀ : Set S := F '' K
  have hK₀ : IsNowhereDense K₀ := F.isInducing.isNowhereDense_image hK
  let V : Set S := {z | 0 < (z : EuclideanSpace ℝ (Fin 5)) (Fin.last 4)}
  have hV : IsOpen V := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ (Fin.last 4)).comp continuous_subtype_val)
  have hnV : sphereNorthPole 3 ∈ V := by
    change 0 < (sphereNorthPole 3 : EuclideanSpace ℝ (Fin 5)) (Fin.last 4)
    rw [sphereNorthPole_last]
    norm_num
  obtain ⟨θ, hθ, hθzero, hθV⟩ :=
    exists_full_euclidean_chart_in_open (n := 4) (sphereNorthPole 3) hV hnV
  have hdense : Dense (closure K₀)ᶜ := interior_eq_empty_iff_dense_compl.mp hK₀
  obtain ⟨y, hyθ, hyK₀⟩ := hdense.inter_open_nonempty (range θ)
    hθ.isOpen_range ⟨θ 0, mem_range_self 0⟩
  obtain ⟨a, rfl⟩ := hyθ
  obtain ⟨T, hTfix, hTpoint⟩ := CellMoves.exists_compression_supported_in_cell hθ
    (K := {sphereNorthPole 3}) isCompact_singleton
    (by rintro x rfl; exact ⟨0, hθzero⟩)
    isClosed_closure.isOpen_compl ⟨a, hyK₀⟩
  have hTnorth : T (sphereNorthPole 3) ∉ closure K₀ := hTpoint (by simp)
  have hTlower : ∀ z ∈ lowerClosedHemisphere 3, T z = z := by
    intro z hz
    apply hTfix
    intro hzθ
    have hznonpos : (z : EuclideanSpace ℝ (Fin 5)) (Fin.last 4) ≤ 0 := hz
    have hzpos : 0 < (z : EuclideanSpace ℝ (Fin 5)) (Fin.last 4) := hθV hzθ
    exact not_lt_of_ge hznonpos hzpos
  have hTinvlower : ∀ z ∈ lowerClosedHemisphere 3, T.symm z = z := by
    intro z hz
    apply T.injective
    rw [T.apply_symm_apply, hTlower z hz]
  have hTimage : T.symm '' lowerClosedHemisphere 3 = lowerClosedHemisphere 3 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [hTinvlower x hx] using hx
    · intro hz
      exact ⟨z, hz, hTinvlower z hz⟩
  let H := F.trans T.symm
  have hHcell : H '' (φ '' closedBall 0 1) = lowerClosedHemisphere 3 := by
    change (T.symm ∘ F) '' (φ '' closedBall 0 1) = _
    rw [image_comp, hFcell, hTimage]
  let q : S := F.symm (T (sphereNorthPole 3))
  have hHq : H q = sphereNorthPole 3 := by simp [H, q]
  have hqnotK : q ∉ K := by
    intro hqK
    exact hTnorth (subset_closure
      ⟨q, hqK, by simp [q]⟩)
  have hqnotcell : q ∉ φ '' closedBall 0 1 := by
    intro hqcell
    have hmem : H q ∈ lowerClosedHemisphere 3 := by
      rw [← hHcell]
      exact mem_image_of_mem H hqcell
    rw [hHq] at hmem
    have hbad : (1 : ℝ) ≤ 0 := by simpa only [mem_lowerClosedHemisphere,
      sphereNorthPole_last] using hmem
    norm_num at hbad
  let ψ := H.symm ∘ roundPunctureChart
  have hψ : IsOpenEmbedding ψ := H.symm.isOpenEmbedding.comp isOpenEmbedding_roundPunctureChart
  have hHinvnorth : H.symm (sphereNorthPole 3) = q := by
    rw [← hHq, H.symm_apply_apply]
  have hrange : range ψ = {q}ᶜ := by
    change range (H.symm ∘ roundPunctureChart) = _
    rw [range_comp, range_roundPunctureChart, H.symm.image_compl, image_singleton, hHinvnorth]
  have hcell : ψ '' closedBall 0 1 = φ '' closedBall 0 1 := by
    change (H.symm ∘ roundPunctureChart) '' closedBall 0 1 = _
    rw [image_comp, roundPunctureChart_image_closedBall, ← hHcell, image_image]
    simp only [H.symm_apply_apply]
    exact image_id _
  refine ⟨q, ψ, hψ, hrange, hcell, ?_, ?_⟩
  · exact fun h => h.elim hqnotK hqnotcell
  · intro x hx
    rw [hrange]
    exact fun heq => hqnotK (heq ▸ hx)

end Poincare4D.FlatSphereStraightening
