import ActualKinkyCornerTarget
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockCorner
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing (Plane normalRadius)
open ActualReembeddingContract
variable {n : ℕ}

theorem outside_mem_negativeFace_iff (sign : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign p ∈ negativeFace sign ↔
      ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
  rw [negativeFace_eq_raw]
  constructor
  · rintro ⟨q,hq⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hq
    have hb := congrArg (fun y : FiniteKinkPorts.Outside n => (y.1 : Plane)) h
    change (q.1 : Plane) = (p.1 : Plane) at hb
    rw [←hb]
    exact mem_sphere_zero_iff_norm.mp q.1.property
  · intro hp
    exact ⟨(⟨(p.1 : Plane),mem_sphere_zero_iff_norm.mpr hp⟩,p.2),rfl⟩

theorem positive_at_outerMark_normal_eq (sign : Fin n → Bool)
    (p : FiniteKinkPorts.OuterTorus n)
    (hp : FiniteKinkPlumbing.outerMark sign p ∈ positiveBoundary sign) :
    ‖(p.2 : Plane)‖ = normalRadius := by
  let y : FiniteKinkPlumbing.outerOpen n := ⟨FiniteKinkPorts.outerMark p,by
    change FiniteKinkPorts.bandRadius n < ‖(p.1 : Plane)‖
    rw [mem_sphere_zero_iff_norm.mp p.1.property]
    dsimp [FiniteKinkPorts.bandRadius]
    linarith⟩
  let S := FiniteKinkBoundary.boundarySet sign \ negativeFace sign
  have hy : y ∈ closure (FiniteKinkPlumbing.outerOpenMap sign ⁻¹' S) := by
    apply (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).isOpenMap.preimage_closure_subset_closure_preimage
    exact hp
  have hclosed : IsClosed {q : FiniteKinkPlumbing.outerOpen n |
      ‖(q.val.2 : Plane)‖ = normalRadius} :=
    isClosed_eq ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)).norm) continuous_const
  have hsub : FiniteKinkPlumbing.outerOpenMap sign ⁻¹' S ⊆
      {q : FiniteKinkPlumbing.outerOpen n | ‖(q.val.2 : Plane)‖ = normalRadius} := by
    intro q hq
    change FiniteKinkPlumbing.outsideInclusion sign q.val ∈ S at hq
    have hboundary := (FiniteKinkBoundary.outsideInclusion_mem_iff sign q.val).mp hq.1
    have hnot : ‖(q.val.1 : Plane)‖ ≠ FiniteKinkPorts.outerRadius n :=
      fun hh => hq.2 ((outside_mem_negativeFace_iff sign q.val).mpr hh)
    exact ((FiniteKinkBoundary.outsideBoundary_iff q.val).mp hboundary).resolve_left hnot
  exact closure_minimal hsub hclosed hy

def inwardScale (n : ℕ) (t : I) : ℝ :=
  1 - (t : ℝ) / (2 * FiniteKinkPorts.outerRadius n)

theorem inwardScale_nonneg (n : ℕ) (t : I) : 0 ≤ inwardScale n t := by
  have hR : (4 : ℝ) ≤ FiniteKinkPorts.outerRadius n := by
    dsimp [FiniteKinkPorts.outerRadius]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hden : 0 < 2 * FiniteKinkPorts.outerRadius n := by linarith
  have hdiv : (t : ℝ) / (2 * FiniteKinkPorts.outerRadius n) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [t.property.2]
  exact sub_nonneg.mpr hdiv

theorem norm_inward_base (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) (t : I) :
    ‖inwardScale n t • (z : Plane)‖ = FiniteKinkPorts.outerRadius n - (t : ℝ) / 2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inwardScale_nonneg n t),
    mem_sphere_zero_iff_norm.mp z.property]
  dsimp [inwardScale]
  field_simp [(FiniteKinkPorts.outerRadius_pos n).ne']

def inwardOutside (p : FiniteKinkPorts.OuterTorus n) (t : I) : FiniteKinkPorts.Outside n :=
  (⟨inwardScale n t • (p.1 : Plane),FiniteKinkPorts.outer_band_mem_base
    (by rw [norm_inward_base]; linarith [t.property.1])
    (by rw [norm_inward_base]; dsimp [FiniteKinkPorts.bandRadius]; linarith [t.property.2])⟩,p.2)

theorem continuous_inwardOutside (p : FiniteKinkPorts.OuterTorus n) : Continuous (inwardOutside p) :=
  ((((continuous_const.sub (continuous_subtype_val.div_const _)).smul continuous_const).subtype_mk _).prodMk
    continuous_const)

theorem inwardOutside_zero (p : FiniteKinkPorts.OuterTorus n) :
    inwardOutside p 0 = FiniteKinkPorts.outerMark p := by
  apply Prod.ext
  · apply Subtype.ext
    simp [inwardOutside,inwardScale,FiniteKinkPorts.outerMark]
  · rfl

theorem inwardOutside_mem_positive_difference (sign : Fin n → Bool)
    (p : FiniteKinkPorts.OuterTorus n) (hp : p ∈ FiniteCorrectedOuterMark.torusBoundary n)
    (t : I) (ht : 0 < t) :
    FiniteKinkPlumbing.outsideInclusion sign (inwardOutside p t) ∈
      FiniteKinkBoundary.boundarySet sign \ negativeFace sign := by
  constructor
  · apply (FiniteKinkBoundary.outsideInclusion_mem_iff sign _).mpr
    apply (FiniteKinkBoundary.outsideBoundary_iff _).mpr
    exact Or.inr hp
  · intro h
    have he := (outside_mem_negativeFace_iff sign _).mp h
    change ‖inwardScale n t • (p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n at he
    rw [norm_inward_base] at he
    have ht' : (0 : ℝ) < (t : ℝ) := ht
    linarith

theorem outer_rim_mem_positiveBoundary (sign : Fin n → Bool)
    (p : FiniteKinkPorts.OuterTorus n) (hp : p ∈ FiniteCorrectedOuterMark.torusBoundary n) :
    FiniteKinkPlumbing.outerMark sign p ∈ positiveBoundary sign := by
  let f : I → Block sign := fun t => FiniteKinkPlumbing.outsideInclusion sign (inwardOutside p t)
  have hf : Continuous f :=
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
      (continuous_inwardOutside p)
  have hz : (0 : I) ∈ closure (Ioi (0 : I)) := by
    rw [closure_Ioi' (show (Ioi (0 : I)).Nonempty from ⟨1,by norm_num⟩)]
    exact (show (0 : I) ≤ 0 from le_rfl)
  have hfz : f 0 ∈ closure (f '' Ioi (0 : I)) :=
    image_closure_subset_closure_image hf ⟨0,hz,rfl⟩
  have hsub : f '' Ioi (0 : I) ⊆
      FiniteKinkBoundary.boundarySet sign \ negativeFace sign := by
    rintro _ ⟨t,ht,rfl⟩
    exact inwardOutside_mem_positive_difference sign p hp t ht
  have h := closure_mono hsub hfz
  change f 0 ∈ positiveBoundary sign at h
  have he : f 0 = FiniteKinkPlumbing.outerMark sign p := by
    change FiniteKinkPlumbing.outsideInclusion sign (inwardOutside p 0) = _
    rw [inwardOutside_zero]
    rfl
  exact he ▸ h

theorem actualKinkyCornerTarget_holds : actualKinkyCornerTarget := by
  intro n sign
  rw [FiniteCorrectedOuterMark.correctedMark_boundary_image]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    rw [negativeFace_eq_raw] at hn
    obtain ⟨p,rfl⟩ := hn
    exact ⟨p,positive_at_outerMark_normal_eq sign p hx,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨outer_rim_mem_positiveBoundary sign p hp,by
      rw [negativeFace_eq_raw]
      exact mem_range_self p⟩

end Poincare4D.ActualKinkyBlockCorner
