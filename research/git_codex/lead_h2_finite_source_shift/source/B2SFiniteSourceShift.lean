import ARCBump
import B2SDiskAssembly

noncomputable section
open Set Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

private theorem finite_source_plateau (n : ℕ) (p q : Fin n → ℂ)
    (hp : ∀ i, ‖p i‖ < 1) (hq : ∀ i, ‖q i‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ i, p i ∈ closedBall 0 r ∧ q i ∈ closedBall 0 r := by
  classical
  let radii := insert (0 : ℝ) (Finset.univ.image fun i : Fin n => max ‖p i‖ ‖q i‖)
  have hzero : 0 ∈ radii := Finset.mem_insert_self _ _
  let m := radii.max' ⟨0,hzero⟩
  have hm0 : 0 ≤ m := radii.le_max' 0 hzero
  have hm1 : m < 1 := by
    have hmem : m ∈ radii := radii.max'_mem _
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact max_lt (hp i) (hq i)
  refine ⟨(m+1)/2, by linarith, by linarith, ?_⟩
  intro i
  have hi : max ‖p i‖ ‖q i‖ ∈ radii :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hbound : max ‖p i‖ ‖q i‖ ≤ m := radii.le_max' _ hi
  rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right]
  exact ⟨(le_max_left _ _).trans (hbound.trans (by linarith)),
    (le_max_right _ _).trans (hbound.trans (by linarith))⟩

/-- One compactly supported source diffeomorphism translates both finite arrays by `-b`. -/
theorem finite_source_shift : FiniteSourceShiftInput := by
  intro n p q hp hq
  obtain ⟨rIn,hrIn,hrIn1,hplateau⟩ := finite_source_plateau n p q hp hq
  let rOut := (rIn+1)/2
  have hlt : rIn < rOut := by dsimp [rOut]; linarith
  have hrOut1 : rOut < 1 := by dsimp [rOut]; linarith
  let χ : ContDiffBump (0 : ℂ) := ⟨rIn,rOut,hrIn,hlt⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport hχ (by simp)
  have hLpos : 0 < (L : ℝ)+1 := by positivity
  refine ⟨1/((L : ℝ)+1), by positivity, ?_⟩
  intro b hb
  have hsmall : L * ‖-b-(0 : ℂ)‖₊ < 1 := by
    change (L : ℝ) * ‖-b-(0 : ℂ)‖ < 1
    rw [sub_zero, norm_neg]
    calc
      (L : ℝ) * ‖b‖ ≤ ((L : ℝ)+1)*‖b‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((L : ℝ)+1)*(1/((L : ℝ)+1)) := mul_lt_mul_of_pos_left hb hLpos
      _ = 1 := by field_simp
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self hrIn.le)
  obtain ⟨φ,hf,hi,_,hformula,hzero⟩ :=
    ARC.bump_diffeomorphism hL hχ (0 : ℂ) (-b) hχ0 hsmall
  let ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ :=
    { toEquiv := φ.toEquiv
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := hi.contMDiff }
  let K := closedBall (0 : ℂ) rOut
  have hbound {z : ℂ} (hz : z ∈ K) : ‖z‖ < 1 :=
    (show ‖z‖ ≤ rOut by simpa [K,mem_closedBall,dist_zero_right] using hz).trans_lt hrOut1
  have hfix (z : ℂ) (hz : z ∉ K) : ψ z = z := by
    have hd : rOut ≤ dist z 0 :=
      (lt_of_not_ge (fun h => hz (mem_closedBall.mpr h))).le
    exact hzero z (χ.zero_of_le_dist hd)
  have htranslate {z : ℂ} (hz : z ∈ closedBall 0 rIn) : ψ z = z-b := by
    change φ z = z-b
    rw [hformula, χ.one_of_mem_closedBall hz, one_smul, sub_zero, sub_eq_add_neg]
  refine ⟨ψ,K,isCompact_closedBall _ _, ?_, hfix, ?_, ?_, ?_⟩
  · intro z hz
    simpa [mem_ball, dist_zero_right] using hbound hz
  · intro z
    constructor
    · intro himage
      by_contra hz
      have he := hfix z (fun h => hz (hbound h).le)
      exact hz (by simpa only [he] using himage)
    · intro hz
      by_contra himage
      have he : ψ z = z := ψ.injective (hfix (ψ z) (fun h => himage (hbound h).le))
      exact himage (by simpa only [he] using hz)
  · intro z
    have hz : ‖z.val‖ = 1 := by
      rw [← dist_zero_right]
      exact mem_sphere.mp z.property
    exact hfix z.val fun h => (ne_of_lt (hbound h)) hz
  · intro i
    exact ⟨htranslate (hplateau i).1,htranslate (hplateau i).2⟩

/-- Radius separation for a given normal filling, using the actual source shift. -/
theorem radiusReparam_of_finite_sources {D : DiskInput E4} (N : EuclideanNormalDisk D) :
    Nonempty (RadiusReparam N) :=
  radiusReparam_of_source_shifts finite_source_shift N

/-- The Euclidean radial-disk output depends on the frozen normal filling input. -/
theorem euclidean_radial_of_normal_filling (H : EuclideanNormalFillingInput) (D : DiskInput E4) :
    Nonempty (RadialDisk D) :=
  euclidean_radial_of_suppliers H finite_source_shift D

end Poincare4D.B2S
