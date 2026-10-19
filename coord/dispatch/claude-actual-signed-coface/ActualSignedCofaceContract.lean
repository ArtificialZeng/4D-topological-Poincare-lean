import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps
import Poincare4D.InfiniteBranchingInterior
import WhiteheadSpanningDiskSlice

/-! The first genuine finite geometric bridge, on the ORIGINAL signed cap.
The X_n tori in Freedman §5 are COATTACHING faces D² × ∂D², whereas cap_trace
parametrizes the attaching seam ∂D² × D². These are not interchanged here.
The original cap and finitePair maps remain unchanged. Pending goals are Prop
definitions, not assumed normal forms or a claim about arbitrary Casson handles.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualSignedRamifiedDesignBridge

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap isClosedEmbedding_cap)
open FiniteKinkPorts (outerRadius outerRadius_pos)

abbrev Parameters := Real.Angle × closedBall (0 : ℂ) 2

/-- Literal closed coattaching-face parameters of the original compact handle.
The longitude is the original NORMAL circle; the entire closed transverse disk
is its original BASE disk. This does not reparameterize the child attaching seam. -/
def cofaceParam (q : ℕ) (a : Parameters) : CompactHandle q :=
  (⟨(outerRadius q / 2) • (a.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (outerRadius_pos q).le (by norm_num) : 0 ≤ outerRadius q / 2)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 a.2.property)
        (div_nonneg (outerRadius_pos q).le (by norm_num) : 0 ≤ outerRadius q / 2)).trans_eq (by ring)⟩,
   ⟨normalRadius • (a.1.toCircle : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num [normalRadius]),
        Circle.norm_coe, mul_one]⟩)

/-- The unchanged actual cap of a one-kink parent, with either original sign. -/
def actualCoface (s : Bool) (a : Parameters) : CompactHandle 1 :=
  cap (fun _ : Fin 1 => s) 0 0 (cofaceParam 0 a)

/-- The literal boundary of the same product handle. -/
def boundarySet (q : ℕ) : Set (CompactHandle q) :=
  {x | ‖(x.1 : ℂ)‖ = outerRadius q ∨ ‖(x.2 : ℂ)‖ = normalRadius}

abbrev BoundarySphere (q : ℕ) := boundarySet q

/-- The entire original parent attaching torus, including its normal rim. -/
def parentOuter (a : FiniteKinkPorts.OuterTorus 1) : BoundarySphere 1 :=
  ⟨(⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2),
    Or.inl (mem_sphere_zero_iff_norm.1 a.1.property)⟩

/-- A concrete signed child tube in the ORIGINAL prototype. True is the
negative self-plumbing sign (the existing signed normal index convention).
This reflects the spatial normal coordinate, without a longitude-dependent
normal twist. Its precise suitability is the pending geometric theorem. -/
def signedTubeParam (s : Bool) (a : Parameters) : Parameters :=
  let y := BingShrinking.Whitehead.tubeChart (a.1, (a.2 : ℂ))
  (y.1, ⟨if s then (starRingEnd ℂ) y.2 else y.2, by
    rw [mem_closedBall_zero_iff]
    have hy : ‖y.2‖ ≤ 2 := BingShrinking.Whitehead.norm_tubeChart_le
      (u := a.1) (mem_closedBall_zero_iff.1 a.2.property)
    cases s
    · change ‖y.2‖ ≤ 2
      exact hy
    · change ‖(starRingEnd ℂ) y.2‖ ≤ 2
      simpa only [Complex.norm_conj] using hy⟩)

/-- Explicit constant orientation gauges only. These retain every longitude
and closed transverse parameter; no longitude-dependent fibre twist is allowed.
Freedman p.394 explicitly leaves mirror-orientation conversions to the reader. -/
def parameterGauge (reverseLongitude reverseNormal : Bool) (a : Parameters) : Parameters :=
  (if reverseLongitude then -a.1 else a.1,
    ⟨if reverseNormal then (starRingEnd ℂ) (a.2 : ℂ) else (a.2 : ℂ), by
      rw [mem_closedBall_zero_iff]
      cases reverseNormal
      · change ‖(a.2 : ℂ)‖ ≤ 2
        exact mem_closedBall_zero_iff.1 a.2.property
      · change ‖(starRingEnd ℂ) (a.2 : ℂ)‖ ≤ 2
        simpa only [Complex.norm_conj] using (mem_closedBall_zero_iff.1 a.2.property)⟩)

/-- CP1: locate the entire ORIGINAL child coface on the original outer sphere,
and exclude the full parent attaching face. No boundary certificate is an input. -/
def CofaceBoundaryCheckpoint : Prop :=
  ∀ (s : Bool) (a : Parameters),
    actualCoface s a ∈ boundarySet 1 ∧ actualCoface s a ∉ Set.range (fun b => (parentOuter b).val)

/-- CP2: a true ambient S³ homeomorphism, fixed on the ENTIRE original parent
attaching torus, identifies the SAME actual coface with the concrete signed
Whitehead tube, by a completely explicit constant orientation gauge in the original longitude and entire closed normal
(transverse-disk) parameter. No arbitrary fibre twist or pair normal form is an
input. The boundary membership proof is produced as part of the conclusion. -/
def SignedFramedWhiteheadCheckpoint : Prop :=
  ∀ s : Bool, ∃ (reverseLongitude reverseNormal : Bool) (H : BoundarySphere 1 ≃ₜ BoundarySphere 1),
    (∀ a : FiniteKinkPorts.OuterTorus 1, H (parentOuter a) = parentOuter a) ∧
    (∀ a : Parameters, ∃ ha : actualCoface s a ∈ boundarySet 1,
      (H ⟨actualCoface s a, ha⟩).val =
        cofaceParam 1 (signedTubeParam s (parameterGauge reverseLongitude reverseNormal a)))

end Poincare4D.ActualSignedRamifiedDesignBridge
