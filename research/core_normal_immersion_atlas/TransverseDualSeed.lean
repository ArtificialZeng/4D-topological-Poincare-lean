import DifferentialNormalComplement
import Mathlib.Topology.Constructions.SumProd

/-! A geometric dual needs only its actual transverse coordinate differential
at its unique intersection. A simultaneous chart straightens the original
surface and the dual, and an actual small closed disk in the dual supplies
the normal patch. No preconstructed whole normal chart or disk patch is input.
The dual may be singular away from this coordinate neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.CoreNormalImmersionAtlas.TransverseDualSeed
open WholeDoubleChart DifferentialNormalComplement
open Poincare4D.ComplementMeridians
open CoreReembedding
open DifferentialGeometry.Topology.VanKampen
variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- The actual transverse dual produces the local-nullity seed. Properness
of f may be weakened to its closed-map consequence; compactness of S² makes
the dual branch closed even when its map has interior singularities. -/
theorem good_of_transverse_dual [T2Space M]
    (f : C(N,M)) (hf : IsClosedMap f)
    (dual : C(GeometricDualMeridian.Sphere,M))
    (a : OpenPartialHomeomorph ℂ N)
    (b : OpenPartialHomeomorph ℂ GeometricDualMeridian.Sphere)
    (c : OpenPartialHomeomorph Ambient M)
    (ha : (0:ℂ) ∈ a.source) (hb : (0:ℂ) ∈ b.source)
    (hc : (0:Ambient) ∈ c.source)
    (hfa : f (a 0) = c 0) (hdb : dual (b 0) = c 0)
    (hfiber : ∀ x, f x = c 0 → x = a 0)
    (hdual : ∀ z, dual z ∈ range f ↔ z = b 0)
    (hF : ContDiffAt ℝ 1 (branchCoordinates f a c) 0)
    (hG : ContDiffAt ℝ 1 (branchCoordinates dual b c) 0)
    (htrans : Function.Bijective
      (((fderiv ℝ (branchCoordinates f a c) 0).coprod
        (fderiv ℝ (branchCoordinates dual b c) 0)) : Ambient → Ambient)) :
    NormalChartNullityPropagation.Good (range f) (c 0) := by
  let : Nonempty N := ⟨a 0⟩
  let : Nonempty GeometricDualMeridian.Sphere := ⟨b 0⟩
  let F : C(N ⊕ GeometricDualMeridian.Sphere,M) :=
    ⟨Sum.elim f dual,continuous_sum_dom.mpr ⟨f.continuous,dual.continuous⟩⟩
  let al := a.trans ((IsOpenEmbedding.inl : IsOpenEmbedding
    (Sum.inl : N → N ⊕ GeometricDualMeridian.Sphere)).toOpenPartialHomeomorph Sum.inl)
  let br := b.trans ((IsOpenEmbedding.inr : IsOpenEmbedding
    (Sum.inr : GeometricDualMeridian.Sphere → N ⊕ GeometricDualMeridian.Sphere)).toOpenPartialHomeomorph Sum.inr)
  have hFc : IsClosedMap F := hf.sumElim dual.continuous.isClosedMap
  have hal : (0:ℂ) ∈ al.source := ⟨ha,mem_univ _⟩
  have hbr : (0:ℂ) ∈ br.source := ⟨hb,mem_univ _⟩
  have hFal : F (al 0) = c 0 := hfa
  have hFbr : F (br 0) = c 0 := hdb
  have htwo : ∀ x, F x = c 0 → x = al 0 ∨ x = br 0 := by
    intro x hx
    cases x with
    | inl x => exact Or.inl (congrArg Sum.inl (hfiber x hx))
    | inr z =>
      have hz : z = b 0 := (hdual z).mp ⟨a 0,hfa.trans hx.symm⟩
      exact Or.inr (congrArg Sum.inr hz)
  obtain ⟨d,hd0,hdcenter,hpre,_⟩ := exists_whole_double_chart F hFc al br c hal hbr hc
    hFal hFbr htwo hF hG htrans
  have hsheets (p : Ambient) (hp : p ∈ d.source) : d p ∈ range f ↔ p.2 = 0 := by
    constructor
    · rintro ⟨x,hx⟩
      rcases (hpre p hp (Sum.inl x)).mp hx.symm with h | h
      · exact h.1
      · have he : (Sum.inl x : N ⊕ GeometricDualMeridian.Sphere) = Sum.inr (b p.2) := h.2
        cases he
    · intro hp2
      have he := (hpre p hp (Sum.inl (a p.1))).mpr (Or.inl ⟨hp2,rfl⟩)
      exact ⟨a p.1,he.symm⟩
  have haxis (z : ℂ) (hz : ((0:ℂ),z) ∈ d.source) : dual (b z) = d (0,z) := by
    have he := (hpre (0,z) hz (Sum.inr (b z))).mpr (Or.inr ⟨rfl,rfl⟩)
    exact he.symm
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp d.open_source 0 hd0
  obtain ⟨s,hs,hbball⟩ := Metric.isOpen_iff.mp b.open_source 0 hb
  let t : NormalCrossingMeridians.Radius r :=
    ⟨min r s / 2,half_pos (lt_min hr hs),
      (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)⟩
  have htr : (t:ℝ) < r := t.property.2
  have hts : (t:ℝ) < s :=
    (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hwsource (w : GeometricDualMeridian.Disk t.val) : (w:ℂ) ∈ b.source :=
    hbball (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt hts))
  have hwchart (w : GeometricDualMeridian.Disk t.val) : ((0:ℂ),(w:ℂ)) ∈ d.source := by
    apply hball
    rw [mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_lt_iff]
    exact ⟨hr,(mem_closedBall_zero_iff.mp w.property).trans_lt htr⟩
  let σ : C(GeometricDualMeridian.Disk t.val,GeometricDualMeridian.Sphere) :=
    ⟨fun w => b w.val,b.continuousOn.comp_continuous continuous_subtype_val hwsource⟩
  have hpatch (w : GeometricDualMeridian.Disk t.val) : dual (σ w) = d (0,(w:ℂ)) :=
    haxis w.val (hwchart w)
  have hσ : Function.Injective σ := by
    intro w v hwv
    have h := congrArg dual hwv
    rw [hpatch,hpatch] at h
    have he := congrArg Prod.snd (d.injOn (hwchart w) (hwchart v) h)
    exact Subtype.ext he
  have hdual' : ∀ z, dual z ∈ range f ↔
      z = σ (GeometricDualMeridian.diskCenter t.property.1) := hdual
  have hgood := LocalNormalMeridianNullity.good_of_geometric_dual hr (range f) d hball
    (fun p hp => hsheets p (hball hp)) t dual σ hσ hdual' hpatch
  simpa only [hdcenter] using hgood

/-- End-to-end complement theorem with an actual transverse dual sphere.
All whole normal charts and the dual normal disk patch are constructed;
only the coordinate differentials and whole fiber/intersection data are input. -/
theorem complement_bijective_of_transverse_dual
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    [ChartedSpace ℂ N] [ConnectedSpace N]
    (f : C(N,M)) (hf : IsProperMap f) {D : Set N} (hD : D.Finite)
    (hregular : ∀ x ∉ D, RegularDifferentialData f (f x))
    (hdouble : ∀ x ∈ D, DoubleDifferentialData f (f x))
    (dual : C(GeometricDualMeridian.Sphere,M))
    (a : OpenPartialHomeomorph ℂ N)
    (b : OpenPartialHomeomorph ℂ GeometricDualMeridian.Sphere)
    (c : OpenPartialHomeomorph Ambient M)
    (ha : (0:ℂ) ∈ a.source) (hb : (0:ℂ) ∈ b.source)
    (hc : (0:Ambient) ∈ c.source) (hq : a 0 ∉ D)
    (hfa : f (a 0) = c 0) (hdb : dual (b 0) = c 0)
    (hdual : ∀ z, dual z ∈ range f ↔ z = b 0)
    (hF : ContDiffAt ℝ 1 (branchCoordinates f a c) 0)
    (hG : ContDiffAt ℝ 1 (branchCoordinates dual b c) 0)
    (htrans : Function.Bijective
      (((fderiv ℝ (branchCoordinates f a c) 0).coprod
        (fderiv ℝ (branchCoordinates dual b c) 0)) : Ambient → Ambient))
    (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (range f)ᶜ) x) := by
  have hclosed : IsClosed (range f) := by
    simpa only [image_univ] using hf.isClosedMap univ isClosed_univ
  have hfiber : ∀ z, f z = c 0 → z = a 0 := by
    obtain ⟨a',c',_,_,_,_,hunique,_,_⟩ := hregular (a 0) hq
    intro z hz
    exact (hunique z (hz.trans hfa.symm)).trans (hunique (a 0) rfl).symm
  have hgood := good_of_transverse_dual f hf.isClosedMap dual a b c ha hb hc hfa hdb
    hfiber hdual hF hG htrans
  apply NormalImmersionComplement.complement_bijective_of_one_regular_seed (E := ℂ)
    (by simp [Complex.rank_real_complex]) f hD hclosed
    (fun z hz => regular_chart_of_differential f hf.isClosedMap (hregular z hz))
    (whole_normal_atlas f hf.isClosedMap hregular hdouble) _ x
  exact ⟨a 0,hq,by simpa only [hfa] using hgood⟩

end Poincare4D.CoreNormalImmersionAtlas.TransverseDualSeed
