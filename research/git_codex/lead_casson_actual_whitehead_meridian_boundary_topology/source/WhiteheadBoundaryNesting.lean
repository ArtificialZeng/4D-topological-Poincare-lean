import WhiteheadBoundaryJordan
import DifferentialGeometry.Topology.PlanarJordan.Transport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology Metric Real Schoenflies
open DifferentialGeometry.Topology.PlanarJordan
open ActualSignedRamifiedDesignBridge (Parameters)

def deck (n : ℤ) : Plane ≃ₜ Plane :=
  Homeomorph.smulOfNeZero (deckFactor n) (deckFactor_pos n).ne'

theorem deck_apply (n : ℤ) (x : Plane) : deck n x = deckFactor n • x := rfl

@[simp] theorem deck_zero (x : Plane) : deck 0 x = x := by
  simp [deck_apply,deckFactor]

@[simp] theorem deck_apply_zero (n : ℤ) : deck n 0 = 0 := by rw [deck_apply, smul_zero]

theorem deck_add (m n : ℤ) (x : Plane) : deck (m + n) x = deck m (deck n x) := by
  simp only [deck_apply,deckFactor,Int.cast_add,add_mul,exp_add,smul_smul]

theorem one_lt_deckFactor : 1 < deckFactor 1 := by
  apply Real.one_lt_exp_iff.mpr
  simp
  positivity

variable {d : C(Disk, Parameters)} {c : BoundaryBicollar d} (a : EdgeCollarLift c)

def deckCurve (n : ℤ) : Set Plane := deck n '' planarCurve a
def deckInside (n : ℤ) : Set Plane := inside (deckCurve a n)
def deckClosed (n : ℤ) : Set Plane := closure (deckInside a n)

@[simp] theorem deckCurve_zero : deckCurve a 0 = planarCurve a := by
  simp [deckCurve]

theorem deckCurve_jordan (n : ℤ) : IsJordanCurve (deckCurve a n) :=
  isJordanCurve_image (deck n) (centre_isJordan a)

theorem deckSeparator (n : ℤ) : IsSeparating (deckCurve a n) :=
  jordan_curve_theorem (deckCurve_jordan a n)

theorem deckInside_eq_image (n : ℤ) : deckInside a n = deck n '' inside (planarCurve a) :=
  (image_inside (deck n) _).symm

theorem deckClosed_eq_image (n : ℤ) : deckClosed a n = deck n '' closure (inside (planarCurve a)) := by
  rw [deckClosed,deckInside_eq_image,(deck n).image_closure]

theorem deckCurve_subset_closed (n : ℤ) : deckCurve a n ⊆ deckClosed a n := by
  rw [deckClosed,deckInside,(IsRegionOf.inside _).closure_eq (deckSeparator a n)]
  exact subset_union_right

theorem deckProjection (n : ℤ) (x : PuncturedPlane) :
    planeProjection ⟨deck n x.val,fun h => x.property ((deck n).injective (h.trans (deck_apply_zero n).symm))⟩
      = planeProjection x := by
  have h : planePolar (cylinderShift n (planePolar.symm x)) =
      ⟨deck n x.val,fun h => x.property ((deck n).injective (h.trans (deck_apply_zero n).symm))⟩ := by
    apply Subtype.ext
    change (planePolar (cylinderShift n (planePolar.symm x))).val = deck n x.val
    rw [planePolar_shift,planePolar.apply_symm_apply,deck_apply]
  rw [← h]
  change cylinderProjection (planePolar.symm (planePolar (cylinderShift n (planePolar.symm x)))) = _
  rw [planePolar.symm_apply_apply,cylinderProjection_shift]
  rfl

theorem plane_trace (x : PuncturedPlane) :
    planeProjection x ∉ outerCut d ↔ ∃ n : ℤ, x.val ∈ deckCurve a n := by
  change cylinderProjection (planePolar.symm x) ∉ outerCut d ↔ _
  rw [cylinder_trace a]
  constructor
  · rintro ⟨n,z,hz⟩
    refine ⟨n,planarCentre a z,mem_range_self z,?_⟩
    have hh := congrArg (fun q => (planePolar q).val) hz
    rw [planePolar.apply_symm_apply] at hh
    exact (planePolar_shift n (liftedCentre a z)).symm.trans hh
  · rintro ⟨n,w,⟨z,rfl⟩,he⟩
    refine ⟨n,z,?_⟩
    apply planePolar.injective
    apply Subtype.ext
    rw [planePolar.apply_symm_apply]
    exact (planePolar_shift n (liftedCentre a z)).trans he

theorem next_curve_disjoint : Disjoint (deckCurve a 1) (planarCurve a) := by
  apply disjoint_left.mpr
  rintro x ⟨_,⟨z,rfl⟩,rfl⟩ ⟨w,hw⟩
  let u : PuncturedPlane := planePolar (liftedCentre a z)
  let v : PuncturedPlane := planePolar (liftedCentre a w)
  have h : v.val = deck 1 u.val := hw
  have hm : planeProjection v = planeProjection u := by
    rw [← deckProjection 1 u]
    exact congrArg planeProjection (Subtype.ext h)
  have hz : w = z := (boundaryMap_isEmbedding c).injective
    ((planeProjection_centre a w).symm.trans (hm.trans (planeProjection_centre a z)))
  subst w
  have hn : ‖u.val‖ = deckFactor 1 * ‖u.val‖ := by
    have ht := congrArg norm h
    rwa [deck_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (deckFactor_pos 1)] at ht
  nlinarith [norm_pos_iff.mpr (show u.val ≠ 0 from u.property),one_lt_deckFactor]

theorem exists_norm_max_centre :
    ∃ p ∈ planarCurve a, ∀ z ∈ planarCurve a, ‖z‖ ≤ ‖p‖ := by
  let : CompactSpace DiskEdge := edgeCircle.symm.compactSpace
  let : Nonempty DiskEdge := ⟨⟨boundaryPoint,boundaryPoint_onBoundary⟩⟩
  have hc := isCompact_range (planarCentre_embedding a).continuous
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
  exact ⟨p,hp,fun z hz => hm hz⟩

theorem radial_outside {p : Plane} (hp : p ∈ planarCurve a)
    (hmax : ∀ z ∈ planarCurve a, ‖z‖ ≤ ‖p‖) {t : ℝ} (ht : 1 < t) :
    t • p ∈ outside (planarCurve a) := by
  let J := planarCurve a
  let f : ℝ → Plane := fun s => s • p
  have hf : Continuous f := continuous_id.smul continuous_const
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr (fun h => zero_not_on_centre a (h ▸ hp))
  have hcover : f '' (Ioi 1 : Set ℝ) ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    rintro x ⟨s,hs,rfl⟩ hx
    have hh := hmax _ hx
    change ‖s • p‖ ≤ ‖p‖ at hh
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hs)] at hh
    have hlt : ‖p‖ < s * ‖p‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show (1 : ℝ) < s from hs) hp0
    exact (not_le_of_gt hlt) hh
  have hpre := (isPreconnected_Ioi : IsPreconnected (Ioi (1 : ℝ))).image f hf.continuousOn
  have hs := hpre.subset_or_subset (centre_separator a).isOpen_inside (centre_separator a).isOpen_outside
      disjoint_inside_outside hcover
  have hn : ¬ f '' (Ioi 1 : Set ℝ) ⊆ inside J := by
    intro h
    obtain ⟨R,hR⟩ := ((centre_separator a).isBounded_inside.subset h).subset_ball (0 : Plane)
    let s := max 2 ((R + 1) / ‖p‖)
    have hs : 1 < s := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    have hb := hR (mem_image_of_mem f hs)
    change dist (s • p) 0 < R at hb
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hs)] at hb
    have hm := (div_le_iff₀ hp0).mp (le_max_right 2 ((R + 1) / ‖p‖))
    linarith
  exact hs.resolve_left hn (mem_image_of_mem f ht)

theorem base_nested (h : EssentialBoundary c) :
    closure (inside (planarCurve a)) ⊆ deckInside a 1 := by
  let J := planarCurve a
  let J₁ := deckCurve a 1
  let K := closure (inside J)
  obtain ⟨p,hp,hmax⟩ := exists_norm_max_centre a
  have hs : J₁ ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    exact fun _ hx hy => disjoint_left.mp (next_curve_disjoint a) hx hy
  have hJ₁ := (deckCurve_jordan a 1).isConnected.isPreconnected.subset_or_subset
    (centre_separator a).isOpen_inside (centre_separator a).isOpen_outside disjoint_inside_outside hs
  have ho : J₁ ⊆ outside J := hJ₁.resolve_left (fun hin =>
    disjoint_left.mp disjoint_inside_outside (hin (mem_image_of_mem (deck 1) hp))
      (radial_outside a hp hmax one_lt_deckFactor))
  have hk : K ⊆ inside J₁ ∪ outside J₁ := by
    rw [inside_union_outside]
    exact fun _ hx hy => ((centre_separator a).outside_eq_compl_closure_inside ▸ ho hy) hx
  have hK := (centre_separator a).isConnected_inside.isPreconnected.closure.subset_or_subset
    (deckSeparator a 1).isOpen_inside (deckSeparator a 1).isOpen_outside disjoint_inside_outside hk
  have h0 := zero_inside_of_essential a h
  have h01 : (0 : Plane) ∈ inside J₁ := by
    change (0 : Plane) ∈ deckInside a 1
    rw [deckInside_eq_image]
    exact ⟨0,h0,deck_apply_zero _⟩
  exact hK.resolve_right (fun hout =>
    disjoint_left.mp disjoint_inside_outside h01 (hout (subset_closure h0)))

theorem nested_successor (h : EssentialBoundary c) (n : ℤ) :
    deckClosed a n ⊆ deckInside a (n + 1) := by
  rw [deckClosed_eq_image,deckInside_eq_image]
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨z,hz,hzy⟩ := (deckInside_eq_image a 1 ▸ base_nested a h) hy
  exact ⟨z,hz,(deck_add n 1 z).trans (congrArg (deck n) hzy)⟩

/-- Every translated central curve is avoided by the region between the
central closed disk and the inside of its first positive translate. -/
theorem gap_avoids_trace (h : EssentialBoundary c) (x : PuncturedPlane)
    (h₀ : x.val ∈ outside (planarCurve a)) (h₁ : x.val ∈ deckInside a 1) :
    planeProjection x ∈ outerCut d := by
  have hm : Monotone (deckClosed a) := monotone_int_of_le_succ
    (fun n => (nested_successor a h n).trans subset_closure)
  by_contra hbad
  obtain ⟨n,hn⟩ := (plane_trace a x).1 hbad
  by_cases hn0 : n ≤ 0
  · have hmem := hm hn0 (deckCurve_subset_closed a n hn)
    have hc : deckClosed a 0 = closure (inside (planarCurve a)) := by
      rw [deckClosed,deckInside,deckCurve_zero]
    exact ((centre_separator a).outside_eq_compl_closure_inside ▸ h₀) (hc ▸ hmem)
  · have hmem : x.val ∈ deckInside a n := by
      by_cases hne : n = 1
      · exact hne.symm ▸ h₁
      · have hle : (1 : ℤ) ≤ n - 1 := by omega
        have hh := nested_successor a h (n - 1) (hm hle (subset_closure h₁))
        simpa only [Int.sub_add_cancel] using hh
    exact inside_subset_compl hmem hn

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
