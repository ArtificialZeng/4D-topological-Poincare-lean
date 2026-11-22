import R3CB4LocalBase
import R3CB4Moves
import R34ZeroNegligible
import R3v2GeometryCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap ContDiff

namespace Poincare4D.Row34R3.B4Model
open FiniteBranchingPlumbingTower (PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (Plane FourSpace firstPlane secondPlane)
open Reembedding44.ZeroKinkCoreComplement (BaseDisk NormalDisk)

private instance noPorts : IsEmpty (PortIndex zeroTree 1) := ⟨fun a => Fin.elim0 a.1⟩

theorem zeroLowerSpines :
    lowerSpine (SpinesR3Assembly.finiteSpines zeroTree 2) 1 =
      lowerSpine (SpinesR3Assembly.finiteSpines zeroTree 2) 0 := by
  apply Subset.antisymm _ (lowerSpine_mono _ (by decide))
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨d,h⟩ := mem_iUnion.mp hx
    obtain ⟨v,z,rfl⟩ := mem_iUnion.mp h
    rcases d with ⟨_ | d,hd⟩
    · exact Or.inl (mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨v, ⟨z,rfl⟩⟩⟩)
    · exact Fin.elim0 v
  · obtain ⟨d,h⟩ := mem_iUnion.mp hx
    obtain ⟨a,_⟩ := mem_iUnion.mp h
    exact Fin.elim0 a.2

private def normalPoint : BaseDisk × NormalDisk :=
  (⟨0, by simp [le_of_lt (FiniteKinkPorts.outerRadius_pos 0)]⟩, ⟨(1 / 16 : ℂ), by
    rw [mem_closedBall_zero_iff]
    norm_num [GlobalSelfPlumbing.normalRadius, norm_div]⟩)

def base : Complement zeroTree := ⟨(coords 2).symm normalPoint, by
  rw [zeroLowerSpines]
  intro h
  have hz := (lowerSpine_zero_coords 2 _ _).mp h
  rw [Homeomorph.apply_symm_apply] at hz
  norm_num [normalPoint] at hz⟩

/-- Literal R3 terminal-model geometry on the standard zero-kink block. -/
def geometry : Row3Geometry zeroTree where
  charts := R2.r2_rootCharts zeroTree
  base := base
  core a := isEmptyElim a
  core_proper a := isEmptyElim a
  core_image a := isEmptyElim a
  core_immersion a := isEmptyElim a
  core_regular a := isEmptyElim a
  core_based a := isEmptyElim a
  torus_radius := 3/4
  torus_radius_mem := by norm_num
  torus a := isEmptyElim a
  torus_eq a := isEmptyElim a
  torus_immersion a := isEmptyElim a
  torus_regular a := isEmptyElim a
  single a := isEmptyElim a
  other_core a := isEmptyElim a

def movedCores : MovedCores geometry where
  core a := isEmptyElim a
  core_proper a := isEmptyElim a
  off_boundary a := isEmptyElim a
  support a := isEmptyElim a
  support_compact a := isEmptyElim a
  track a := isEmptyElim a
  track_zero a := isEmptyElim a
  track_one a := isEmptyElim a
  track_fixed a := isEmptyElim a
  immersion a := isEmptyElim a
  regular a := isEmptyElim a
  crossings a := isEmptyElim a
  disjoint a := isEmptyElim a
  dual a := isEmptyElim a
  dual_immersion a := isEmptyElim a
  dual_regular a := isEmptyElim a
  geometric a := isEmptyElim a
  dual_other a := isEmptyElim a

theorem movedCores_nonempty : Nonempty (MovedCores geometry) := ⟨movedCores⟩

def configuration : B4Configuration geometry where
  core := movedCores.core
  proper := movedCores.core_proper
  off_boundary := movedCores.off_boundary
  immersion := movedCores.immersion
  regular := movedCores.regular
  crossings := movedCores.crossings
  disjoint := movedCores.disjoint
  core_based a := isEmptyElim a
  dual := movedCores.dual
  dual_immersion := movedCores.dual_immersion
  dual_regular := movedCores.dual_regular
  dual_based a := isEmptyElim a
  intersections a := isEmptyElim a
  pairing a := isEmptyElim a

theorem noExcess : ¬ configuration.HasExcessPair := fun ⟨a,_,_⟩ => isEmptyElim a

/-- Separately exercise the local IFT on two occupied transverse sheets.
These are the actual coordinate-plane immersions in the R2 intersection API. -/
theorem coordinateSheetChart :
    ∃ (r : ℝ) (_hr : 0 < r)
      (Φ : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r) → FourSpace),
      IsOpenEmbedding Φ ∧
      (∀ k, Φ k = k.val) ∧
      (∀ k, Φ k ∈ range firstPlane ↔ k.val.2 = 0) ∧
      (∀ k, Φ k ∈ range firstPlane ∪ range secondPlane ↔ k.val.1 = 0 ∨ k.val.2 = 0) := by
  let l := ContinuousLinearMap.inl ℝ Plane Plane
  let r := ContinuousLinearMap.inr ℝ Plane Plane
  let F : FourSpace → FourSpace := fun p => l (0 + p.1) + r (0 + p.2) - 0
  have hF (p : FourSpace) : F p = p := by
    rcases p with ⟨u,v⟩
    simp [F,l,r]
  have hl : ContDiffAt ℝ ∞ l (0 : Plane) := l.contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞ r (0 : Plane) := r.contDiff.contDiffAt
  have hsum := hasFDerivAt_sheetSum (y₀ := (0 : FourSpace)) hl hr
  have he : (fderiv ℝ l 0).coprod (fderiv ℝ r 0) = ContinuousLinearMap.id ℝ FourSpace := by
    rw [l.hasFDerivAt.fderiv, r.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    simp [l,r]
  have hf : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ FourSpace :
      FourSpace →L[ℝ] FourSpace) (0,0) := by
    change HasFDerivAt F (ContinuousLinearMap.id ℝ FourSpace) (0,0)
    rw [← he]
    exact hsum.2
  let c := hsum.1.toOpenPartialHomeomorph F hf (by simp)
  have h0 : (0,0) ∈ c.source := hsum.1.mem_toOpenPartialHomeomorph_source hf (by simp)
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp c.open_source _ h0
  have hprod : ball (0 : Plane) s ×ˢ ball (0 : Plane) s ⊆ c.source := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hp.1 hp.2
  let Φ : ↥(ball (0 : Plane) s ×ˢ ball (0 : Plane) s) → FourSpace := fun k => c k.val
  have hΦ : IsOpenEmbedding Φ :=
    c.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion hprod ((isOpen_ball.prod isOpen_ball).preimage continuous_subtype_val))
  have hΦ_read (k : ↥(ball (0 : Plane) s ×ˢ ball (0 : Plane) s)) : Φ k = k.val := hF k.val
  have h1 (p : FourSpace) : p ∈ range firstPlane ↔ p.2 = 0 := by
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro h
      exact ⟨p.1, Prod.ext rfl h.symm⟩
  have h2 (p : FourSpace) : p ∈ range secondPlane ↔ p.1 = 0 := by
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro h
      exact ⟨p.2, Prod.ext h.symm rfl⟩
  exact ⟨s,hs,Φ,hΦ,hΦ_read,fun k => by rw [hΦ_read,h1],
    fun k => by rw [hΦ_read, mem_union, h1, h2, or_comm]⟩

end Poincare4D.Row34R3.B4Model
