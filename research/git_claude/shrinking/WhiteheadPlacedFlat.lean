import WhiteheadLimitQuotient

/-!
# The placed disks are flat 2-cells

`IsFlatTwoCell C` asks for an open embedding of the WHOLE of `ℝ⁴` carrying the plane disk `plane ∩ closedBall 0 1`
onto `C`. This file shows that flat 2-cells stay flat under maps that are only an open embedding NEAR the cell, and
applies this to the parent placement of the capsule disks.

* `exists_thin_reparam`: for every open `V ⊆ ℝ⁴` containing the plane disk there is an open embedding
  `τ : ℝ⁴ → ℝ⁴` with range in `V` carrying the plane disk onto itself. It is the existing `compress M` (Mathlib's
  `univUnitBall`, `ChartPlaneFlat`) followed by the linear shrink of the two normal coordinates.
* `IsFlatTwoCell.image_of_openOn`: for `f` continuous, injective and open on an open `U ⊇ C`, the image
  `f '' C` of a flat 2-cell is a flat 2-cell.
* The parent placement `parentLift n` has these three properties on `{x | (x.1, x.2.2) ∈ univ ×ˢ ball 0 2}`. The
  reason is that `rotChart` maps the open tube of radius `2` into normal radius `≤ 17/64`, and `tubeChart` is an
  open map on its source.
* `isFlatTwoCell_placedDisk`: every placed sub-induction disk is a flat 2-cell. `exists_outer_family_flat` adds this
  to the prototype outer induction.

Not claimed: flatness of the IMAGES in the Casson design (§8 persistence through the actual quotient), nullity,
ramified designs, DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

local notation "ℝ⁴" => Poincare4D.BingShrinking.E4

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Function

section ThinReparam

/-- The normal shrink `(t, (y, w)) ↦ (c t, (c y, w))` in the coordinates of `coordHomeo`. -/
def normalShrink (c : ℝ) (hc : c ≠ 0) : ℝ × (ℝ × ℂ) ≃ₜ ℝ × (ℝ × ℂ) :=
  (Homeomorph.mulLeft₀ c hc).prodCongr ((Homeomorph.mulLeft₀ c hc).prodCongr (Homeomorph.refl ℂ))

theorem normalShrink_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × (ℝ × ℂ)) :
    normalShrink c hc p = (c * p.1, (c * p.2.1, p.2.2)) := rfl

/-- The homeomorphism of `ℝ⁴` shrinking the two normal coordinates by `c`. -/
def normalShrinkE (c : ℝ) (hc : c ≠ 0) : ℝ⁴ ≃ₜ ℝ⁴ :=
  coordHomeo.trans ((normalShrink c hc).trans coordHomeo.symm)

theorem normalShrinkE_of_plane (c : ℝ) (hc : c ≠ 0) {y : ℝ⁴} (hy : y ∈ plane) : normalShrinkE c hc y = y := by
  have h : normalShrink c hc (coordHomeo y) = coordHomeo y := by
    rw [normalShrink_apply, coordHomeo_apply, hy.1, hy.2, mul_zero]
  show coordHomeo.symm (normalShrink c hc (coordHomeo y)) = y
  rw [h, coordHomeo.symm_apply_apply]

theorem coordHomeo_symm_apply' (p : ℝ × (ℝ × ℂ)) : coordHomeo.symm p = !₂[p.2.2.re, p.2.2.im, p.2.1, p.1] := rfl

theorem normalShrinkE_apply (c : ℝ) (hc : c ≠ 0) (y : ℝ⁴) :
    normalShrinkE c hc y = !₂[y 0, y 1, c * y 2, c * y 3] := by
  show coordHomeo.symm (normalShrink c hc (coordHomeo y)) = _
  rw [normalShrink_apply, coordHomeo_apply, coordHomeo_symm_apply']
  simp

theorem isCompact_planeDisk : IsCompact (plane ∩ closedBall (0 : ℝ⁴) 1) :=
  (isCompact_closedBall (0 : ℝ⁴) 1).inter_left isClosed_plane

theorem sq_norm_E4 (y : ℝ⁴) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

theorem sq_norm_vec4 (a b c d : ℝ) : ‖(!₂[a, b, c, d] : ℝ⁴)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [sq_norm_E4]
  simp

theorem dist_vec4 (a b c d a' b' c' d' : ℝ) :
    dist (!₂[a, b, c, d] : ℝ⁴) !₂[a', b', c', d'] =
      √((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 + (d - d') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
  simp [Real.dist_eq, sq_abs]

/-- **A thin reparametrization of `ℝ⁴`.** For every open `V ⊆ ℝ⁴` containing the plane disk there is an open
embedding `τ : ℝ⁴ → ℝ⁴` with range in `V` carrying the plane disk onto itself. -/
theorem exists_thin_reparam {V : Set ℝ⁴} (hV : IsOpen V) (hDV : plane ∩ closedBall (0 : ℝ⁴) 1 ⊆ V) :
    ∃ τ : ℝ⁴ → ℝ⁴, IsOpenEmbedding τ ∧
      τ '' (plane ∩ closedBall (0 : ℝ⁴) 1) = plane ∩ closedBall (0 : ℝ⁴) 1 ∧ range τ ⊆ V := by
  obtain ⟨ε, hε, hthick⟩ := isCompact_planeDisk.exists_thickening_subset_open hV hDV
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε'def]; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε'def]; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε'def]; exact min_le_left _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 / ε' := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = √(1 + 1 / M ^ 2) := ⟨_, rfl⟩
  have hM2 : 1 / M ^ 2 = ε' ^ 2 / 4 := by rw [hMdef]; field_simp; norm_num
  have hK1 : 1 < K := by
    rw [hKdef, Real.lt_sqrt zero_le_one]
    have : 0 < 1 / M ^ 2 := by positivity
    linarith
  have hKpos : 0 < K := zero_lt_one.trans hK1
  have hKle : K ≤ 1 + ε' / 8 := by
    rw [hKdef, ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 + ε' / 8 by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hM2]
    nlinarith
  have hnorm : ∀ x, ‖compress M x‖ < K := fun x => hKdef ▸ norm_compress_lt hM x
  set c : ℝ := ε' / 8 with hcdef
  have hc : 0 < c := by positivity
  set τ : ℝ⁴ → ℝ⁴ := normalShrinkE c hc.ne' ∘ compress M with hτdef
  refine ⟨τ, ?_, ?_, ?_⟩
  · exact (normalShrinkE c hc.ne').isOpenEmbedding.comp
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_compress M) (injective_compress hM)
        (isOpenMap_compress hM))
  · rw [hτdef, image_comp, compress_image_planeDisk hM]
    have hfix : EqOn (normalShrinkE c hc.ne') id (plane ∩ closedBall (0 : ℝ⁴) 1) := fun y hy =>
      normalShrinkE_of_plane c hc.ne' hy.1
    rw [hfix.image_eq, image_id]
  · rintro _ ⟨x, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    set y := compress M x with hydef
    have hy := hnorm x
    have hyK : ‖y‖ ^ 2 < K ^ 2 := by
      have := norm_nonneg y
      nlinarith
    have hsq := sq_norm_E4 y
    refine ⟨!₂[y 0 / K, y 1 / K, 0, 0], ⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), sq_norm_vec4, div_pow, div_pow]
      have hK2 : 0 < K ^ 2 := by positivity
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero, ← add_div, div_le_one hK2]
      nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
    · have hτx : τ x = !₂[y 0, y 1, c * y 2, c * y 3] := normalShrinkE_apply c hc.ne' y
      rw [hτx, dist_vec4, Real.sqrt_lt' hε]
      -- the in-plane defect `1 - 1/K` is at most `c`
      set u : ℝ := 1 - 1 / K with hudef
      have hu0 : 0 ≤ u := by
        rw [hudef, sub_nonneg, div_le_one hKpos]; exact hK1.le
      have huc : u ≤ c := by
        have h1 : u = (K - 1) / K := by rw [hudef]; field_simp
        rw [h1]
        exact (div_le_self (by linarith) hK1.le).trans (by linarith)
      have e0 : y 0 - y 0 / K = u * y 0 := by rw [hudef]; ring
      have e1 : y 1 - y 1 / K = u * y 1 := by rw [hudef]; ring
      rw [e0, e1, sub_zero, sub_zero]
      have hc8 : c ≤ 1 / 8 := by rw [hcdef]; linarith
      have hu2 : u ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hu0 huc 2
      have hb : (u * y 0) ^ 2 + (u * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      have hcK : c ^ 2 * ‖y‖ ^ 2 ≤ c ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hyK.le (by positivity)
      have hK2 : K ^ 2 ≤ 4 := by nlinarith
      have hfin : c ^ 2 * K ^ 2 < ε ^ 2 := by
        have : c ^ 2 * K ^ 2 ≤ c ^ 2 * 4 := mul_le_mul_of_nonneg_left hK2 (by positivity)
        have hcε : c < ε / 2 := by rw [hcdef]; linarith
        nlinarith
      linarith

end ThinReparam

/-! ### Flat 2-cells under maps that are open embeddings near the cell -/

/-- **Flat 2-cells persist under local open embeddings.** If `f` is continuous, injective and open on an open
`U ⊇ C`, then the image of a flat 2-cell `C` is a flat 2-cell. -/
theorem IsFlatTwoCell.image_of_openOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X}
    (hC : IsFlatTwoCell C) {U : Set X} (hU : IsOpen U) (hCU : C ⊆ U) {f : X → Y} (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hopen : ∀ V : Set X, IsOpen V → V ⊆ U → IsOpen (f '' V)) : IsFlatTwoCell (f '' C) := by
  obtain ⟨φ, hφ, hφD⟩ := hC
  have hV : IsOpen (φ ⁻¹' U) := hφ.continuous.isOpen_preimage _ hU
  have hDV : plane ∩ closedBall (0 : ℝ⁴) 1 ⊆ φ ⁻¹' U := fun x hx => hCU (hφD ▸ mem_image_of_mem φ hx)
  obtain ⟨τ, hτ, hτD, hτV⟩ := exists_thin_reparam hV hDV
  have hmem : ∀ x, φ (τ x) ∈ U := fun x => hτV (mem_range_self x)
  refine ⟨fun x => f (φ (τ x)), ?_, ?_⟩
  · have hcont : Continuous fun x => f (φ (τ x)) := hf.comp_continuous (hφ.continuous.comp hτ.continuous) hmem
    have hinj' : Injective fun x => f (φ (τ x)) := fun x x' h =>
      hτ.injective (hφ.injective (hinj (hmem x) (hmem x') h))
    have hop : IsOpenMap fun x => f (φ (τ x)) := by
      intro W hW
      have h1 : IsOpen (φ '' (τ '' W)) := hφ.isOpenMap _ (hτ.isOpenMap _ hW)
      have h2 : φ '' (τ '' W) ⊆ U := by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact hmem x
      have h3 : (fun x => f (φ (τ x))) '' W = f '' (φ '' (τ '' W)) := by rw [image_image, image_image]
      rw [h3]
      exact hopen _ h1 h2
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj' hop
  · have h3 : (fun x => f (φ (τ x))) '' (plane ∩ closedBall (0 : ℝ⁴) 1) =
        f '' (φ '' (τ '' (plane ∩ closedBall (0 : ℝ⁴) 1))) := by rw [image_image, image_image]
    rw [h3, hτD, hφD]

/-! ### The parent placement is an open embedding near the capsule disks -/

section ParentOpen

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The open tube of normal radius `2`. -/
def ballTube : Set (Real.Angle × ℂ) := univ ×ˢ ball (0 : ℂ) 2

theorem isOpen_ballTube : IsOpen ballTube := isOpen_univ.prod isOpen_ball

theorem ballTube_subset_stageT : ballTube ⊆ stageT := fun _ hx => ⟨hx.1, ball_subset_closedBall hx.2⟩

/-- `rotChart` maps the closed tube into normal radius `≤ 17/64`, in particular into the open tube. -/
theorem rotChart_mem_ballTube {x : Real.Angle × ℂ} (hx : x ∈ stageT) : rotChart x ∈ ballTube := by
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have h := norm_tubeChart_le_seventeen_sixtyfourths (u := (rotSrc x).1) (z := x.2) (mem_closedBall_zero_iff.1 hx.2)
  show ‖(tubeChart (rotSrc x)).2‖ < 2
  exact lt_of_le_of_lt h (by norm_num)

theorem mapsTo_spatialParent_ballTube (n : ℕ) : MapsTo (spatialParent n) ballTube ballTube := by
  intro x hx
  cases n with
  | zero => exact hx
  | succ n =>
    rw [spatialParent_succ]
    exact rotChart_mem_ballTube (ballTube_subset_stageT (mapsTo_spatialParent_ballTube n hx))

/-- The source rotation as a homeomorphism. -/
def rotSrcHomeo : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (Homeomorph.addRight (rotA : Real.Angle)).prodCongr (Homeomorph.refl ℂ)

theorem rotSrcHomeo_apply (x : Real.Angle × ℂ) : rotSrcHomeo x = rotSrc x := rfl

/-- `rotChart` is an open map on open subsets of the open tube. -/
theorem isOpen_image_rotChart {B : Set (Real.Angle × ℂ)} (hB : IsOpen B) (hBT : B ⊆ ballTube) :
    IsOpen (rotChart '' B) := by
  have h1 : rotChart '' B = tubeChart '' (rotSrcHomeo '' B) := by
    rw [image_image]
    rfl
  rw [h1]
  refine tubeChart.isOpen_image_of_subset_source (rotSrcHomeo.isOpenMap _ hB) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [rotSrcHomeo_apply]
  exact rotSrc_mem_source (ballTube_subset_stageT (hBT hx))

/-- The iterated parent chart is an open map on open subsets of the open tube. -/
theorem isOpen_image_spatialParent (n : ℕ) {B : Set (Real.Angle × ℂ)} (hB : IsOpen B) (hBT : B ⊆ ballTube) :
    IsOpen (spatialParent n '' B) := by
  induction n with
  | zero => rw [spatialParent_zero, image_id]; exact hB
  | succ n ih =>
    rw [spatialParent_succ_eq, image_comp]
    exact isOpen_image_rotChart ih ((mapsTo_spatialParent_ballTube n).mono_left hBT).image_subset

/-- The placement domain: spatial part in the open tube. -/
def placeDomain : Set Ambient := {x | (x.1, x.2.2) ∈ ballTube}

/-- The coordinate reshuffle `x ↦ ((x.1, x.2.2), x.2.1)`. -/
def splitAmbient (x : Ambient) : (Real.Angle × ℂ) × ℝ := ((x.1, x.2.2), x.2.1)

theorem continuous_splitAmbient : Continuous splitAmbient :=
  (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd)

theorem isOpen_placeDomain : IsOpen placeDomain :=
  isOpen_ballTube.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

theorem injOn_parentLift (n : ℕ) : InjOn (parentLift n) placeDomain := by
  intro x hx y hy h
  have h1 : spatialParent n (x.1, x.2.2) = spatialParent n (y.1, y.2.2) := by
    have e1 : (parentLift n x).1 = (parentLift n y).1 := by rw [h]
    have e2 : (parentLift n x).2.2 = (parentLift n y).2.2 := by rw [h]
    exact Prod.ext e1 e2
  have h2 : x.2.1 = y.2.1 := by
    have e : (parentLift n x).2.1 = (parentLift n y).2.1 := by rw [h]
    exact e
  have h3 := injOn_spatialParent n (ballTube_subset_stageT hx) (ballTube_subset_stageT hy) h1
  have e1 : x.1 = y.1 := by have := congrArg Prod.fst h3; exact this
  have e2 : x.2.2 = y.2.2 := by have := congrArg Prod.snd h3; exact this
  exact Prod.ext e1 (Prod.ext h2 e2)

/-- **The parent placement is an open map on open subsets of the placement domain.** -/
theorem isOpen_image_parentLift (n : ℕ) {V : Set Ambient} (hV : IsOpen V) (hVD : V ⊆ placeDomain) :
    IsOpen (parentLift n '' V) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  -- a product neighbourhood of `splitAmbient x` inside `splitAmbient '' V`
  have hW : IsOpen ((fun q : (Real.Angle × ℂ) × ℝ => ((q.1.1, q.2, q.1.2) : Ambient)) ⁻¹' V) :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hxW : splitAmbient x ∈ (fun q : (Real.Angle × ℂ) × ℝ => ((q.1.1, q.2, q.1.2) : Ambient)) ⁻¹' V := hx
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1 hW _ _ hxW
  refine ⟨((fun q : (Real.Angle × ℂ) × ℝ => ((q.1.1, q.2, q.1.2) : Ambient))) ''
    ((spatialParent n '' (A ∩ ballTube)) ×ˢ B), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨_, b⟩, ⟨⟨a, ⟨haA, haT⟩, rfl⟩, hb⟩, rfl⟩
    have hmemV : ((a.1, b, a.2) : Ambient) ∈ V :=
      hAB (show ((a, b) : (Real.Angle × ℂ) × ℝ) ∈ A ×ˢ B from ⟨haA, hb⟩)
    exact ⟨((a.1, b, a.2) : Ambient), hmemV, rfl⟩
  · have hopenAB : IsOpen ((spatialParent n '' (A ∩ ballTube)) ×ˢ B) :=
      (isOpen_image_spatialParent n (hA.inter isOpen_ballTube) inter_subset_right).prod hB
    have hhomeo : IsOpenMap (fun q : (Real.Angle × ℂ) × ℝ => ((q.1.1, q.2, q.1.2) : Ambient)) := by
      let h : (Real.Angle × ℂ) × ℝ ≃ₜ Ambient :=
        { toFun := fun q => (q.1.1, q.2, q.1.2)
          invFun := splitAmbient
          left_inv := fun q => rfl
          right_inv := fun x => rfl
          continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
          continuous_invFun := continuous_splitAmbient }
      exact h.isOpenMap
    exact hhomeo _ hopenAB
  · exact ⟨⟨spatialParent n (x.1, x.2.2), x.2.1⟩, ⟨⟨(x.1, x.2.2), ⟨hxA, hVD hx⟩, rfl⟩, hxB⟩, rfl⟩

theorem continuousOn_parentLift_placeDomain (n : ℕ) : ContinuousOn (parentLift n) placeDomain :=
  continuousOn_parentLift n fun _ hx => ballTube_subset_stageT hx

/-- The lifted capsule disk lies in the placement domain (its spatial part has normal radius `≤ 1/4`). -/
theorem heightLift_truncDisk_subset_placeDomain (θ : ℝ × ℝ → ℝ) : heightLift θ '' truncDisk 2 ⊆ placeDomain := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 : |p.2| ≤ 1 := (truncDisk_subset_spanDomain 2 hp).1
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have := norm_spanMap_snd_le h1
  show ‖(spanMap p).2‖ < 2
  linarith

/-- **Every placed capsule disk with a flat lift is a flat 2-cell.** -/
theorem isFlatTwoCell_placedDisk (v : List Bool) {θ : ℝ × ℝ → ℝ} (hflat : IsFlatTwoCell (heightLift θ '' truncDisk 2)) :
    IsFlatTwoCell (placedDisk v θ) :=
  IsFlatTwoCell.image_of_openOn hflat isOpen_placeDomain (heightLift_truncDisk_subset_placeDomain θ)
    (continuousOn_parentLift_placeDomain v.length) (injOn_parentLift v.length)
    (fun _ hV hVD => isOpen_image_parentLift v.length hV hVD)

/-- **The prototype outer induction with flat placed disks.** The output of `exists_outer_family_components`
together with: every placed disk is a flat 2-cell of `Ambient`. -/
theorem exists_outer_family_flat (I : List Bool → Type*) [∀ v, Finite (I v)] :
    ∃ (W : List Bool → ℝ) (θ : (v : List Bool) → I v → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
      (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
        TaggedOutput (I v) v (ε v) (κ v) (W v) (θ v)) ∧
      (∀ v (t : I v), IsFlatTwoCell (placedDisk v (θ v t))) ∧
      (∀ v (t : I v), ∀ x ∈ placedDisk v (θ v t),
        x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ v v' : List Bool, v ≠ v' → ∀ (t : I v) (t' : I v'),
        Disjoint (placedDisk v (θ v t)) (placedDisk v' (θ v' t'))) ∧
      (∀ v (t : I v), ∀ x ∈ whSet, (placedDisk v (θ v t) ∩ connectedComponentIn whSet x).Subsingleton) ∧
      (∀ x ∈ whSet, ∀ (a b : Σ v, I v), (placedDisk a.1 (θ a.1 a.2) ∩ connectedComponentIn whSet x).Nonempty →
        (placedDisk b.1 (θ b.1 b.2) ∩ connectedComponentIn whSet x).Nonempty → a = b) := by
  obtain ⟨W, θ, ε, κ, hgood, h1, h2, h3, h4⟩ := exists_outer_family_components I
  refine ⟨W, θ, ε, κ, hgood, fun v t => ?_, h1, h2, h3, h4⟩
  obtain ⟨-, -, -, hout⟩ := hgood v
  obtain ⟨-, -, -, -, hdisk, -⟩ := hout
  exact isFlatTwoCell_placedDisk v (hdisk t).2.2.2.2.2.2.1

end ParentOpen

end Poincare4D.BingShrinking.Whitehead
