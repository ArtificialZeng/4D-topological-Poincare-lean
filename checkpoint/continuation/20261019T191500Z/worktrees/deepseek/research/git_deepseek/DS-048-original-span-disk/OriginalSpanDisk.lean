import CapsuleDomain
import WhiteheadSpanningDiskHeight

noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D.BingShrinking.Whitehead

namespace DS048OriginalSpanDisk

/-! ### 1. The capsule is the original parameter domain -/

theorem spanA_lt_spanB : spanA < spanB := by
  unfold spanA spanB
  have h := Real.pi_pos
  linarith

theorem capsule_spanDomain :
    DS047CapsuleDomain.capsule spanA spanB spanD = spanDomain := rfl

theorem isCompact_spanDomain : IsCompact spanDomain := by
  rw [← capsule_spanDomain]
  exact DS047CapsuleDomain.isCompact_capsule spanA spanB spanD spanA_lt_spanB spanD_pos

theorem interior_spanDomain : interior spanDomain = spanInner := by
  rw [← capsule_spanDomain,
    DS047CapsuleDomain.interior_capsule spanA spanB spanD spanA_lt_spanB spanD_pos]
  ext p
  simp only [mem_setOf_eq, spanInner, spanCap]

theorem frontier_spanDomain : frontier spanDomain = spanEdge := by
  rw [← closure_sdiff_interior, isCompact_spanDomain.isClosed.closure_eq, interior_spanDomain]
  rfl

/-! ### 2. The height lift is a closed embedding with a homeomorphism onto its image -/

theorem isClosedEmbedding_lift (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ) :
    IsClosedEmbedding (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) := by
  haveI : CompactSpace spanDomain := isCompact_iff_compactSpace.mp isCompact_spanDomain
  have hcont : Continuous (fun p : spanDomain =>
      heightLift (fun q => y₀ + spanHeight ε q) p) :=
    (continuous_heightLift_spanHeight ε y₀).comp continuous_subtype_val
  have hinj : Function.Injective (fun p : spanDomain =>
      heightLift (fun q => y₀ + spanHeight ε q) p) := by
    intro p q hpq
    exact Subtype.ext (injOn_heightLift_spanHeight hε y₀ p.property q.property hpq)
  exact Continuous.isClosedEmbedding hcont hinj

/-- The homeomorphism from the original parameter domain onto the image of the actual lift. -/
noncomputable def spanLiftHomeomorph (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ) :
    spanDomain ≃ₜ
      Set.range (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) := by
  classical
  haveI : CompactSpace spanDomain := isCompact_iff_compactSpace.mp isCompact_spanDomain
  let f : spanDomain →
      Set.range (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) :=
    fun p => ⟨heightLift (fun q => y₀ + spanHeight ε q) p, ⟨p, rfl⟩⟩
  have hfcont : Continuous f :=
    Continuous.subtype_mk ((continuous_heightLift_spanHeight ε y₀).comp continuous_subtype_val) _
  have hfinj : Function.Injective f := by
    intro p q hpq
    have h : heightLift (fun q => y₀ + spanHeight ε q) p =
        heightLift (fun q => y₀ + spanHeight ε q) q := congrArg Subtype.val hpq
    exact Subtype.ext (injOn_heightLift_spanHeight hε y₀ p.property q.property h)
  have hfsurj : Function.Surjective f := by
    rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hfcont

theorem spanLiftHomeomorph_apply (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ) (p : spanDomain) :
    (spanLiftHomeomorph ε hε y₀ p).val =
      heightLift (fun q => y₀ + spanHeight ε q) p := rfl

/-! ### 3. A homeomorphism from the literal square to the original parameter domain -/

/-- Restriction of the proved global capsule homeomorphism to the closed unit square. -/
noncomputable def squareHomeomorph :
    DS047CapsuleDomain.unitSquare ≃ₜ spanDomain := by
  classical
  let H := DS047CapsuleDomain.capsuleHomeomorph spanA spanB spanD spanA_lt_spanB spanD_pos
  have himg : H '' DS047CapsuleDomain.unitSquare = spanDomain := by
    rw [DS047CapsuleDomain.capsuleHomeomorph_image_square spanA spanB spanD spanA_lt_spanB
      spanD_pos, capsule_spanDomain]
  haveI : CompactSpace DS047CapsuleDomain.unitSquare :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f : DS047CapsuleDomain.unitSquare → spanDomain :=
    fun p => ⟨H p.val, by rw [← himg]; exact Set.mem_image_of_mem H p.property⟩
  have hfcont : Continuous f :=
    Continuous.subtype_mk (H.continuous.comp continuous_subtype_val) _
  have hfinj : Function.Injective f := by
    intro p q hpq
    have h : H p.val = H q.val := congrArg Subtype.val hpq
    exact Subtype.ext (H.injective h)
  have hfsurj : Function.Surjective f := by
    intro q
    have hq : q.val ∈ H '' DS047CapsuleDomain.unitSquare := by
      rw [himg]; exact q.property
    obtain ⟨p, hp, hpq⟩ := hq
    exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hfcont

theorem squareHomeomorph_apply (p : DS047CapsuleDomain.unitSquare) :
    (squareHomeomorph p).val =
      (DS047CapsuleDomain.mid spanA spanB +
        p.val.1 * DS047CapsuleDomain.radius spanA spanB spanD p.val.2, p.val.2) := rfl

/-- The square parametrization of the actual embedded carrier. -/
noncomputable def squareParametrization (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ) :
    DS047CapsuleDomain.unitSquare ≃ₜ
      Set.range (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) :=
  squareHomeomorph.trans (spanLiftHomeomorph ε hε y₀)

theorem squareParametrization_apply (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ)
    (p : DS047CapsuleDomain.unitSquare) :
    (squareParametrization ε hε y₀ p).val =
      heightLift (fun q => y₀ + spanHeight ε q) (squareHomeomorph p).val := rfl

/-! ### 4. The lifted frontier is the original core at level `y₀` -/

theorem lift_image_frontier (ε : ℝ) (y₀ : ℝ) :
    heightLift (fun q => y₀ + spanHeight ε q) '' frontier spanDomain =
      Set.range (fun u : Real.Angle =>
        (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient)) := by
  rw [frontier_spanDomain]
  exact heightLift_spanHeight_image_spanEdge ε y₀

theorem lift_image_subset_solidTorus (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ)
    (hy : |y₀| + ε ≤ 2) :
    (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) '' univ ⊆
      solidTorus 2 := by
  rintro _ ⟨p, -, rfl⟩
  exact heightLift_spanHeight_mem_solidTorus hε.le hy p.property

end DS048OriginalSpanDisk
#print axioms DS048OriginalSpanDisk.capsule_spanDomain
#print axioms DS048OriginalSpanDisk.isCompact_spanDomain
#print axioms DS048OriginalSpanDisk.interior_spanDomain
#print axioms DS048OriginalSpanDisk.frontier_spanDomain
#print axioms DS048OriginalSpanDisk.isClosedEmbedding_lift
#print axioms DS048OriginalSpanDisk.spanLiftHomeomorph_apply
#print axioms DS048OriginalSpanDisk.squareHomeomorph_apply
#print axioms DS048OriginalSpanDisk.squareParametrization_apply
#print axioms DS048OriginalSpanDisk.lift_image_frontier
#print axioms DS048OriginalSpanDisk.lift_image_subset_solidTorus
