import Submission.P4D.Port436
import Submission.P4D.AnchoredTubeGeometry
import Submission.P4D.PunctureRaySeedPrimitive
import Submission.P4D.CuspInOpenRay
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual chart inside an original punctured radial corridor. -/
noncomputable section
set_option autoImplicit false
namespace PureEndCorridor
open Set Topology
open Poincare4D.PunctureRaySeedPrimitive
open LashofTubeAssembly LashofTubeAssembly.AnchoredFlatChartFamily
abbrev P := ({0}ᶜ : Set E4)

def radialStem (q : P) : Set P :=
  {x | ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (x : E4) = t • (q : E4)}

private theorem normalized_linear (w : E4) (hw : w ≠ 0) :
    ∃ A : E4 ≃L[ℝ] E4, A (EuclideanSpace.single 0 1) = w := by
  let e : E4 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by
    intro h
    have := congrArg (fun x : E4 => x 0) h
    simp [e] at this
  have h0 : LinearIndependent ℝ (fun _ : Unit => e) := linearIndependent_unique_iff.mpr he
  have h1 : LinearIndependent ℝ (fun _ : Unit => w) := linearIndependent_unique_iff.mpr hw
  let f := h0.linearCombinationEquiv.symm.trans h1.linearCombinationEquiv
  obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨A.toContinuousLinearEquiv, ?_⟩
  have h := hA (h0.linearCombinationEquiv (Finsupp.single () 1))
  simpa [f] using h.symm

private theorem split_axis (t : ℝ) :
    splitFour.symm (t, 0) = t • (EuclideanSpace.single 0 1 : E4) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [splitFour]

private theorem inv4_smul (t : ℝ) (ht : 0 < t) (x : E4) :
    inv4 (t • x) = t⁻¹ • inv4 x := by
  simp only [inv4, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub,
    sub_zero, vadd_eq_add, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    smul_smul]
  congr 1
  field_simp

/-- The original point and original open corridor supply an actual full chart;
no frame, width, properness, or desired-chart certificate is assumed. -/
theorem exists_regular_in_radial_corridor
    (q : P) (O : Set P) (hO : IsOpen O) (hstem : radialStem q ⊆ O) :
    ∃ r : RegularRayChart P 3, r.center = q ∧ range r.F ⊆ O := by
  obtain ⟨A, hA⟩ := normalized_linear (inv4 q) (puncturedInversion q).property
  let B : Model ≃ₜ E4 := splitFour.symm.trans A.toHomeomorph
  have hB0 : B 0 = 0 := by
    change A (splitFour.symm (0, 0)) = 0
    rw [split_axis]
    simp
  have hBaxis (t : ℝ) : B (t, 0) = t • inv4 q := by
    change A (splitFour.symm (t, 0)) = _
    rw [split_axis, map_smul, hA]
  let V : Set Model := B ⁻¹' (Subtype.val '' (puncturedInversion ⁻¹' O))
  have hV : IsOpen V :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
      (hO.preimage puncturedInversion.continuous)).preimage B.continuous
  have hz : (0, (0 : EuclideanSpace ℝ (Fin 3))) ∉ V := by
    rintro ⟨x, hx, he⟩
    exact x.property (he.trans hB0)
  have hray : ∀ t : ℝ, 3 / 4 ≤ t → (t, (0 : EuclideanSpace ℝ (Fin 3))) ∈ V := by
    intro t ht
    have htpos : 0 < t := by linarith
    have htne : t ≠ 0 := ne_of_gt htpos
    have hxne : t • (inv4 q) ≠ 0 :=
      smul_ne_zero htne (puncturedInversion q).property
    let x : P := ⟨t • inv4 q, hxne⟩
    refine ⟨x, ?_, (hBaxis t).symm⟩
    apply hstem
    refine ⟨t⁻¹, inv_pos.mpr htpos, ?_, ?_⟩
    · rw [inv_eq_one_div]
      apply (div_le_iff₀ htpos).mpr
      linarith
    · change inv4 (t • inv4 q) = t⁻¹ • (q : E4)
      rw [inv4_smul t htpos, inv4_inv4]
  obtain ⟨hGopen, hGproper, hGsub, hGcenter⟩ := CuspInOpenRay.G_properties V hV hz hray
  have hnonzero (x : Model) : B (CuspInOpenRay.G V x) ≠ 0 := by
    obtain ⟨y, hy, he⟩ := hGsub (mem_range_self x)
    intro h
    exact y.property (he.trans h)
  let g : Model → P := fun x => ⟨B (CuspInOpenRay.G V x), hnonzero x⟩
  have hbg : IsOpenEmbedding (B ∘ CuspInOpenRay.G V) := B.isOpenEmbedding.comp hGopen
  have hg : IsOpenEmbedding g := by
    refine ⟨hbg.isEmbedding.codRestrict _ hnonzero, ?_⟩
    have he : range g = Subtype.val ⁻¹' range (B ∘ CuspInOpenRay.G V) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩; exact mem_range_self _
      · rintro ⟨z, hz'⟩; exact ⟨z, Subtype.ext hz'⟩
    rw [he]
    exact hbg.isOpen_range.preimage continuous_subtype_val
  have hgp : IsProperMap (fun x : HalfSpace 3 => g x.1) :=
    isProperMap_of_comp_of_inj (hg.continuous.comp continuous_subtype_val)
      continuous_subtype_val (B.isProperMap.comp hGproper) Subtype.val_injective
  let F : Model → P := puncturedInversion ∘ g
  let r : RegularRayChart P 3 :=
    { F := F
      ray := fun t => F (1 + t.1, 0)
      openEmbedding := puncturedInversion.isOpenEmbedding.comp hg
      properHalf := puncturedInversion.isProperMap.comp hgp
      axis := fun _ _ => rfl }
  refine ⟨r, ?_, ?_⟩
  · apply Subtype.ext
    change inv4 (B (CuspInOpenRay.G V (1, 0))) = (q : E4)
    rw [hGcenter, hBaxis, one_smul, inv4_inv4]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, he⟩ := hGsub (mem_range_self x)
    have hgy : g x = y := Subtype.ext he.symm
    change puncturedInversion (g x) ∈ O
    rw [hgy]
    exact hy

/-- A nonempty original corridor: the original center is e0/16 and the
whole constructed chart stays inside the original punctured ball of radius 3/16. -/
theorem small_ball_calibration :
    ∃ r : RegularRayChart P 3,
      (r.center : E4) = (1 / 16 : ℝ) • EuclideanSpace.single 0 1 ∧
      range r.F ⊆ {x : P | ‖(x : E4)‖ < 3 / 16} := by
  let q : P := ⟨(1 / 16 : ℝ) • EuclideanSpace.single 0 1, by
    intro h
    have hh := congrArg (fun x : E4 => x 0) h
    norm_num at hh⟩
  have hqnorm : ‖(q : E4)‖ = 1 / 16 := by
    simp [q, norm_smul]
  obtain ⟨r, hr, hR⟩ := exists_regular_in_radial_corridor q
    {x : P | ‖(x : E4)‖ < 3 / 16}
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const) (by
      rintro x ⟨t, ht, ht2, hx⟩
      change ‖(x : E4)‖ < 3 / 16
      rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hqnorm]
      linarith)
  exact ⟨r, congrArg Subtype.val hr, hR⟩

end PureEndCorridor
