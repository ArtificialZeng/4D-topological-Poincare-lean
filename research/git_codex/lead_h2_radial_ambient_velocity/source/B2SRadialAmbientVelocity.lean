import B2SRadialVelocity
import B2SGraphTangentExtension

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology Manifold Bundle
open scoped ContDiff Manifold

namespace Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "I₄" => 𝓘(ℝ,E4)
local notation "Iᴺ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E4))

/-- The transition ends strictly inside the interval used for interpolation. -/
private def velocityTimeCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 1) * Real.smoothTransition (3 - 2 * t)

private theorem velocityTimeCutoff_contDiff : ContDiff ℝ ∞ velocityTimeCutoff := by
  have ha : ContDiff ℝ ∞ (fun t : ℝ => 2 * t + 1) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hb : ContDiff ℝ ∞ (fun t : ℝ => 3 - 2 * t) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact (Real.smoothTransition.contDiff.comp ha).mul
    (Real.smoothTransition.contDiff.comp hb)

private theorem velocityTimeCutoff_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    velocityTimeCutoff t = 1 := by
  rw [velocityTimeCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t + 1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 2*t), one_mul]

private theorem velocityTimeCutoff_zero {t : ℝ} (ht : t ≤ -(1 / 2) ∨ 3 / 2 ≤ t) :
    velocityTimeCutoff t = 0 := by
  rcases ht with ht | ht
  · rw [velocityTimeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2*t + 1 ≤ 0),
      zero_mul]
  · rw [velocityTimeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 2*t ≤ 0),
      mul_zero]

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
  [IsManifold I₄ ∞ L] [T2Space L] [SecondCountableTopology L]

/-- The actual radial movie derivative is the restriction of a smooth
ambient time-dependent spatial field with one compact spacetime bound. -/
theorem exists_radial_ambient_velocity {D : DiskInput L} (R : RadialDisk D) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ (V : (q : ℝ × L) → TangentSpace I₄ q.2) (K : Set (ℝ × L)),
      ContMDiff Iᴺ (I₄).tangent ∞ (fun q => (⟨q.2, V q⟩ : TangentBundle I₄ L)) ∧
      IsCompact K ∧ K ⊆ (univ : Set ℝ) ×ˢ (D.V \ D.A) ∧
      (∀ q ∉ K, V q = 0) ∧
      ∀ (t : ℝ) (z : Circle), V (t, radialMovie R r (t, z)) = radialMovieVelocity R r (t, z) := by
  let g := radialMovieGraph R r
  let w : (p : ℝ × Circle) → TangentSpace Iᴺ (g p) := fun p => (radialGraphVelocity R r p).2
  let S : Set (ℝ × Circle) := Icc (-1 : ℝ) 2 ×ˢ univ
  let O : Set (ℝ × L) := (univ : Set ℝ) ×ˢ (D.V \ D.A)
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace E4 L
  let : SigmaCompactSpace (ℝ × L) := inferInstance
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hO : IsOpen O := isOpen_univ.prod (D.open_V.sdiff D.closed)
  have hg : IsSmoothEmbedding ((Iₜ).prod (𝓡 1)) Iᴺ ∞ g :=
    (radialMovieGraph_proper_smoothEmbedding R hr0 hr1).2
  have hw : ContMDiff ((Iₜ).prod (𝓡 1)) (Iᴺ).tangent ∞
      (fun p => (⟨g p, w p⟩ : TangentBundle Iᴺ (ℝ × L))) :=
    radialGraphVelocity_smooth R r
  obtain ⟨_, hspace, himage⟩ := radialMovieGraph_image_control R hr0 hr1
  have hSO : g '' S ⊆ O := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨mem_univ _, hspace ((himage (mem_range_self p)).2)⟩
  obtain ⟨X, K, hX, hK, hKO, hX0, hread⟩ :=
    exists_supported_graph_tangent_extension hg w hw hS hO hSO
  let X' : (q : ℝ × L) → TangentSpace Iᴺ q := fun q => velocityTimeCutoff q.1 • X q
  have hτ : ContMDiff Iᴺ Iₜ ∞ (fun q : ℝ × L => velocityTimeCutoff q.1) :=
    velocityTimeCutoff_contDiff.contMDiff.comp contMDiff_fst
  have hX' : ContMDiff Iᴺ (Iᴺ).tangent ∞
      (fun q => (⟨q, X' q⟩ : TangentBundle Iᴺ (ℝ × L))) := hτ.smul_section hX
  let V : (q : ℝ × L) → TangentSpace I₄ q.2 := fun q => (X' q).2
  have hsnd : ContMDiff Iᴺ I₄ ∞ (@Prod.snd ℝ L) := contMDiff_snd
  have hV : ContMDiff Iᴺ (I₄).tangent ∞ (fun q => (⟨q.2, V q⟩ : TangentBundle I₄ L)) := by
    refine ((hsnd.contMDiff_tangentMap (m := ∞) (by simp)).comp hX').congr (fun q => ?_)
    exact (tangentMap_prodSnd (I := Iₜ) (I' := I₄)
      (p := (⟨q, X' q⟩ : TangentBundle Iᴺ (ℝ × L)))).symm
  refine ⟨V, K, hV, hK, hKO, ?_, ?_⟩
  · intro q hq
    change (velocityTimeCutoff q.1 • X q).2 = 0
    rw [hX0 q hq, smul_zero]
    rfl
  · intro t z
    let p : ℝ × Circle := (t, z)
    change (velocityTimeCutoff t • X (g p)).2 = radialMovieVelocity R r p
    by_cases ht : t ∈ Icc (-1 : ℝ) 2
    · rw [hread p (show p ∈ S from ⟨ht, mem_univ _⟩)]
      change velocityTimeCutoff t • radialMovieVelocity R r p = radialMovieVelocity R r p
      by_cases hm : t ∈ Icc (0 : ℝ) 1
      · rw [velocityTimeCutoff_one hm.1 hm.2, one_smul]
      · have h : t < 0 ∨ 1 < t := by
          simpa only [mem_Icc, not_and_or, not_le] using hm
        rw [radialMovieVelocity_zero_of_plateau R r p (h.elim (Or.inl ∘ le_of_lt)
          (Or.inr ∘ le_of_lt)), smul_zero]
    · have h : t < -1 ∨ 2 < t := by
        simpa only [mem_Icc, not_and_or, not_le] using ht
      have hcut : t ≤ -(1 / 2) ∨ 3 / 2 ≤ t :=
        h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
      rw [velocityTimeCutoff_zero hcut, zero_smul]
      exact (radialMovieVelocity_zero_of_plateau R r p
        (h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))).symm

/-- Specialize the ambient extension to the same physical chart and radius
as the integrated radial graph. -/
theorem exists_small_physical_radial_ambient_velocity
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L)
      (V : (q : ℝ × L) → TangentSpace I₄ q.2) (K : Set (ℝ × L)),
      0 < r ∧ r < 1 ∧
      ContMDiffOn I₄ I₄ ∞ e e.source ∧ ContMDiffOn I₄ I₄ ∞ e.symm e.target ∧
      e.target ⊆ D.V \ D.A ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z) ∧
      (∀ t ≤ 0, ∀ z : Circle, radialMovie R r (t, z) = e (r • z.val, 0)) ∧
      (∀ t ≥ 1, ∀ z : Circle, radialMovie R r (t, z) = D.F z.val) ∧
      ContMDiff Iᴺ (I₄).tangent ∞ (fun q => (⟨q.2, V q⟩ : TangentBundle I₄ L)) ∧
      IsCompact K ∧ K ⊆ (univ : Set ℝ) ×ˢ (D.V \ D.A) ∧
      (∀ q ∉ K, V q = 0) ∧
      ∀ (t : ℝ) (z : Circle), V (t, radialMovie R r (t, z)) = radialMovieVelocity R r (t, z) := by
  obtain ⟨r, e, hr0, hr1, he, hei, hsafe, hclosed, _, _, _, _, _, _, _, h0, h1⟩ :=
    exists_small_physical_radial_time_graph L D R
  obtain ⟨V, K, hV, hK, hKO, hV0, hread⟩ := exists_radial_ambient_velocity R hr0 hr1.le
  exact ⟨r, e, V, K, hr0, hr1, he, hei, hsafe, hclosed, h0, h1, hV, hK, hKO, hV0, hread⟩

end Poincare4D.B2S
