import ActualWholeFiniteFramedHandle
import ActualStandardPrototypeBridge
import CapBoundaryTrace

/-! Genuine local four-dimensional carriers in the ORIGINAL parent handle.
The free real interval is retained in the original child normal modulus.
The whole-handle map is produced by the existing unconditional theorem.
No carrier conjugacy, shrinking map, fibre or quotient assertion is an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.Actual4DCarrierGeometry

open Set Metric Topology Function
open Poincare4D.GlobalSelfPlumbing
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualFiniteFramedAssembly
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.ActualBoundaryTrace

abbrev Levels := Set.Icc (-2 : ℝ) 2
abbrev CarrierParameters := Levels × Parameters

def boundaryLevel : Levels := ⟨-2, by constructor <;> norm_num⟩
def centerLevel : Levels := ⟨0, by constructor <;> norm_num⟩

def radialFactor (y : Levels) : ℝ := (6 - (y : ℝ)) / 8

theorem radialFactor_bounds (y : Levels) : (1 / 2 : ℝ) ≤ radialFactor y ∧ radialFactor y ≤ 1 := by
  have h := y.property
  dsimp [radialFactor]
  constructor <;> linarith [h.1, h.2]

theorem radialFactor_pos (y : Levels) : 0 < radialFactor y := by
  linarith [(radialFactor_bounds y).1]

theorem radialFactor_boundary : radialFactor boundaryLevel = 1 := by norm_num [radialFactor, boundaryLevel]

/-- The complete original child coface with an actual inward normal collar.
The independent real coordinate is NOT forgotten. -/
def childCollar (m : ℕ) (p : CarrierParameters) : CompactHandle m :=
  ((cofaceParam m p.2).1,
    ⟨radialFactor p.1 • ((cofaceParam m p.2).2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (radialFactor_pos p.1).le,
        cofaceParam_normal]
      exact mul_le_of_le_one_left (by norm_num [normalRadius]) (radialFactor_bounds p.1).2⟩)

theorem norm_childCollar_normal (m : ℕ) (p : CarrierParameters) :
    ‖((childCollar m p).2 : ℂ)‖ = radialFactor p.1 * normalRadius := by
  change ‖radialFactor p.1 • ((cofaceParam m p.2).2 : ℂ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (radialFactor_pos p.1).le, cofaceParam_normal]

theorem continuous_childCollar (m : ℕ) : Continuous (childCollar m) := by
  have hc : Continuous (fun p : CarrierParameters => cofaceParam m p.2) :=
    (continuous_cofaceParam m).comp continuous_snd
  have hr : Continuous (fun p : CarrierParameters => radialFactor p.1) := by
    unfold radialFactor
    fun_prop
  exact hc.fst.prodMk ((hr.smul (continuous_subtype_val.comp hc.snd)).subtype_mk _)

theorem injective_cofaceParam (m : ℕ) : Injective (cofaceParam m) := by
  intro a b h
  apply (cofaceHomeomorph m).injective
  exact Subtype.ext (Subtype.ext h)

theorem injective_childCollar (m : ℕ) : Injective (childCollar m) := by
  intro p q h
  have hn := congrArg (fun x : CompactHandle m => ‖(x.2 : ℂ)‖) h
  rw [norm_childCollar_normal, norm_childCollar_normal] at hn
  have hy : p.1 = q.1 := by
    apply Subtype.ext
    dsimp [radialFactor] at hn
    have hr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    nlinarith
  have hb := congrArg Prod.fst h
  have hw := congrArg (fun x : CompactHandle m => (x.2 : ℂ)) h
  change radialFactor p.1 • ((cofaceParam m p.2).2 : ℂ) =
    radialFactor q.1 • ((cofaceParam m q.2).2 : ℂ) at hw
  rw [hy] at hw
  have hw' := congrArg (fun z : ℂ => (radialFactor q.1)⁻¹ • z) hw
  simp only [smul_smul, inv_mul_cancel₀ (radialFactor_pos q.1).ne', one_smul] at hw'
  exact Prod.ext hy (injective_cofaceParam m (Prod.ext hb (Subtype.ext hw')))

theorem isClosedEmbedding_childCollar (m : ℕ) : IsClosedEmbedding (childCollar m) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_childCollar m)
    (injective_childCollar m) (continuous_childCollar m).isClosedMap

theorem childCollar_boundary (m : ℕ) (a : Parameters) :
    childCollar m (boundaryLevel, a) = cofaceParam m a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change radialFactor boundaryLevel • ((cofaceParam m a).2 : ℂ) = _
    rw [radialFactor_boundary, one_smul]

/-- Exact geometric range: the whole original closed normal annulus. -/
theorem range_childCollar (m : ℕ) :
    range (childCollar m) = {x : CompactHandle m | normalRadius / 2 ≤ ‖(x.2 : ℂ)‖} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change normalRadius / 2 ≤ ‖((childCollar m p).2 : ℂ)‖
    rw [norm_childCollar_normal]
    have hp := (radialFactor_bounds p.1).1
    have hn : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    nlinarith
  · intro hx
    change normalRadius / 2 ≤ ‖(x.2 : ℂ)‖ at hx
    let r := ‖(x.2 : ℂ)‖
    have hn : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    have hr : 0 < r := by dsimp [r]; linarith
    have hr1 : r ≤ normalRadius := mem_closedBall_zero_iff.1 x.2.property
    have hc : ‖(normalRadius / r) • (x.2 : ℂ)‖ = normalRadius := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hn hr).le]
      exact div_mul_cancel₀ _ hr.ne'
    let v : CompactHandle m := (x.1, ⟨(normalRadius / r) • (x.2 : ℂ), mem_closedBall_zero_iff.2 hc.le⟩)
    have hv : ‖(v.2 : ℂ)‖ = normalRadius := hc
    obtain ⟨a, ha⟩ := mem_range_cofaceParam_of_normal v hv
    have hratio0 : (1 / 2 : ℝ) ≤ r / normalRadius := (le_div_iff₀ hn).2 (by dsimp [r]; linarith)
    have hratio1 : r / normalRadius ≤ 1 := (div_le_one hn).2 hr1
    let y : Levels := ⟨6 - 8 * (r / normalRadius), by constructor <;> linarith⟩
    have hy : radialFactor y = r / normalRadius := by dsimp [radialFactor, y]; ring
    refine ⟨(y, a), ?_⟩
    apply Prod.ext
    · change (cofaceParam m a).1 = v.1
      exact congrArg (fun v : CompactHandle m => v.1) ha
    · apply Subtype.ext
      change radialFactor y • ((cofaceParam m a).2 : ℂ) = (x.2 : ℂ)
      rw [hy, ha]
      change (r / normalRadius) • ((normalRadius / r) • (x.2 : ℂ)) = _
      rw [smul_smul, show r / normalRadius * (normalRadius / r) = 1 by field_simp, one_smul]

/-- The already proved original G, internally selected without a new input. -/
def framedHandle {n : ℕ} (sign : Fin n → Bool) : CompactHandle n ≃ₜ CompactHandle n :=
  Classical.choose (actualWholeHandleFramed sign)

theorem framedHandle_parentOuter {n : ℕ} (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    framedHandle sign (parentOuterN p).val = (parentOuterN p).val :=
  (Classical.choose_spec (actualWholeHandleFramed sign)).1 p

theorem framedHandle_coface {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    framedHandle sign (multiCoface sign k a) = multiTarget sign (fun _ => true) sign k a :=
  (Classical.choose_spec (actualWholeHandleFramed sign)).2 k a

theorem framedHandle_mem_boundary_iff {n : ℕ} (sign : Fin n → Bool) (x : CompactHandle n) :
    framedHandle sign x ∈ boundarySet n ↔ x ∈ boundarySet n :=
  ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff (FiniteKinkPorts.outerRadius_pos n)
    (by norm_num [normalRadius]) (FiniteKinkPorts.outerRadius_pos n) (by norm_num [normalRadius])
    (framedHandle sign) x

/-- A genuine original-cap carrier, retaining all four dimensions. -/
def carrier {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (p : CarrierParameters) : CompactHandle n :=
  framedHandle sign (CassonDesignRealization.ArbitraryTree.cap sign k m (childCollar m p))

theorem isClosedEmbedding_carrier {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) :
    IsClosedEmbedding (carrier sign k m) :=
  (framedHandle sign).isClosedEmbedding.comp
    ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_cap sign k m).comp
      (isClosedEmbedding_childCollar m))

theorem carrier_mem_framed_cap {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (p : CarrierParameters) :
    carrier sign k m p ∈ framedHandle sign '' range (CassonDesignRealization.ArbitraryTree.cap sign k m) :=
  ⟨_, ⟨childCollar m p, rfl⟩, rfl⟩

theorem range_carrier {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) :
    range (carrier sign k m) = framedHandle sign ''
      (CassonDesignRealization.ArbitraryTree.cap sign k m ''
        {x : CompactHandle m | normalRadius / 2 ≤ ‖(x.2 : ℂ)‖}) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨childCollar m p, (range_childCollar m).subset ⟨p, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨p, hp⟩ := (range_childCollar m).superset hq
    exact ⟨p, congrArg (fun q => framedHandle sign (CassonDesignRealization.ArbitraryTree.cap sign k m q)) hp⟩

/-- A concrete original-map obstruction to identifying this collar with the
ENTIRE four-dimensional cap: the original zero-normal core is missing. -/
theorem exists_framedCap_not_mem_carrier {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) :
    ∃ z ∈ framedHandle sign '' range (CassonDesignRealization.ArbitraryTree.cap sign k m),
      z ∉ range (carrier sign k m) := by
  let x : CompactHandle m :=
    (⟨0, mem_closedBall_self (FiniteKinkPorts.outerRadius_pos m).le⟩,
      ⟨0, mem_closedBall_self (by norm_num [normalRadius])⟩)
  refine ⟨framedHandle sign (CassonDesignRealization.ArbitraryTree.cap sign k m x),
    ⟨_, ⟨x, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  have he : childCollar m p = x :=
    (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_cap sign k m).injective
      ((framedHandle sign).injective hp)
  have hb := (range_childCollar m).subset ⟨p, rfl⟩
  rw [he] at hb
  change normalRadius / 2 ≤ ‖(0 : ℂ)‖ at hb
  norm_num [normalRadius] at hb

/-- The actual boundary slice, with the existing corrected sign/gauge/framing. -/
theorem carrier_boundary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (a : Parameters) :
    carrier sign k m (boundaryLevel, a) = cofaceParam n (stdPattern sign k a) := by
  unfold carrier
  rw [childCollar_boundary, cap_cofaceParam, framedHandle_coface]
  exact (cofaceParam_patternStd sign (fun _ => true) sign k a).symm

/-- Only the endpoint y=-2 of the real collar is on the parent boundary. -/
theorem carrier_mem_boundary_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (p : CarrierParameters) :
    carrier sign k m p ∈ boundarySet n ↔ p.1 = boundaryLevel := by
  change framedHandle sign (CassonDesignRealization.ArbitraryTree.cap sign k m (childCollar m p)) ∈ _ ↔ _
  rw [framedHandle_mem_boundary_iff, cap_mem_boundary_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hn := cofaceParam_normal m a
    rw [ha, norm_childCollar_normal] at hn
    apply Subtype.ext
    dsimp [radialFactor, boundaryLevel] at hn ⊢
    have hr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    nlinarith
  · intro hy
    have hp : p = (boundaryLevel, p.2) := Prod.ext hy rfl
    rw [hp, childCollar_boundary]
    exact ⟨p.2, rfl⟩

theorem carrier_center_not_mem_boundary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (a : Parameters) :
    carrier sign k m (centerLevel, a) ∉ boundarySet n := by
  rw [carrier_mem_boundary_iff]
  intro h
  have h' := congrArg Subtype.val h
  norm_num [centerLevel, boundaryLevel] at h'

/-- The entire carrier boundary trace equals the entire closed standard tube. -/
theorem carrier_range_inter_boundary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) :
    range (carrier sign k m) ∩ boundarySet n = range (fun a => cofaceParam n (stdPattern sign k a)) := by
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hb⟩
    have hy := (carrier_mem_boundary_iff sign k m p).1 hb
    refine ⟨p.2, ?_⟩
    rw [show p = (boundaryLevel, p.2) from Prod.ext hy rfl, carrier_boundary]
  · rintro ⟨a, rfl⟩
    change cofaceParam n (stdPattern sign k a) ∈ range (carrier sign k m) ∩ boundarySet n
    rw [← carrier_boundary sign k m a]
    exact ⟨⟨(boundaryLevel, a), rfl⟩, (carrier_mem_boundary_iff sign k m _).2 rfl⟩

/-- Distinct ORIGINAL ports have disjoint complete four-dimensional carriers. -/
theorem disjoint_carriers {n : ℕ} (sign : Fin n → Bool) {k l : Fin n} (hkl : k ≠ l) (m j : ℕ) :
    Disjoint (range (carrier sign k m)) (range (carrier sign l j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 (CassonDesignRealization.ArbitraryTree.disjoint_caps sign hkl m j)
    ⟨childCollar m p, rfl⟩ ⟨childCollar j q, (framedHandle sign).injective hq⟩

/-- The whole carrier misses the complete original parent attaching torus. -/
theorem carrier_ne_parentOuter {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (p : CarrierParameters) (a : FiniteKinkPorts.OuterTorus n) :
    carrier sign k m p ≠ (parentOuterN a).val := by
  intro h
  have he : CassonDesignRealization.ArbitraryTree.cap sign k m (childCollar m p) = (parentOuterN a).val :=
    (framedHandle sign).injective (h.trans (framedHandle_parentOuter sign a).symm)
  exact CassonDesignRealization.ArbitraryTree.outer_not_mem_cap sign k m a ⟨childCollar m p, he⟩

end Poincare4D.Actual4DCarrierGeometry
