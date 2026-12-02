import B7Theorem42ActualPlacement
import B7RoofDeformation
import B7ExteriorShell

/-! On the entire old root block, the actual adjusted children meet exactly the compressed marks. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped ContinuousMap
namespace Poincare4D.B7WholeExterior
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7Theorem42Actual B7BBranch Row4Design SmoothStageLead SeamCompression
open GlobalSelfPlumbing (normalRadius)

variable {Q : LevelTree}

private theorem adjustChild_range_canonical (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    {lam : ℝ} (hp : 0 < lam) (hl : lam < 1) :
    let F := adjustChild G pin C hs ha J agree lam hp hl
    range F.map ⊆ range (canonical C F.height_pos F.height_lt hp hl hs) := by
  subst a
  dsimp only
  rintro y ⟨x,hx⟩
  exact ⟨J.into.into x,hx⟩

private theorem canonical_oldMark {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) {h lam : ℝ} (hh : 0 < h) (hhε : h < C.ε)
    (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0) (p : FiniteKinkPorts.OuterTorus s.count)
    (hx : s.childMark p ∈ range (canonical C hh hhε hp hl hs)) :
    ∃ a : FiniteKinkPorts.OuterTorus s.count, s.childMark (compressMark lam hp hl a) =
      s.childMark p := by
  obtain ⟨r,_,hz,he⟩ := B7Parent.exists_zeroRead_mark C p
  let q : ℂ × ℂ := ((r : ℂ), (s.delta / normalRadius) • (p.2 : ℂ))
  have hq₀ : q.1.im = 0 := Complex.ofReal_im r
  have hq : q ∈ strip s.delta h := ⟨by rw [hq₀], by rw [hq₀]; exact hh.le, hz⟩
  change C.Γ q = s.childMark p at he
  have hnorm := (B7Exterior.gamma_mem_canonical_range_iff C hh hhε hp hl hs hq).1 (he.symm ▸ hx)
  rw [hq₀, B7Exterior.scale_at_zero] at hnorm
  let w : ℂ × ℂ := (q.1, lam⁻¹ • q.2)
  have hw : ‖w.2‖ ≤ s.delta := by
    change ‖lam⁻¹ • q.2‖ ≤ s.delta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact (div_le_iff₀ hp).2 (by rwa [mul_comm])
  have hW : compressCoord h lam w = q := by
    refine Prod.ext (show (compressCoord h lam w).1 = q.1 from rfl) ?_
    change scale h lam q.1.im • (lam⁻¹ • q.2) = q.2
    rw [hq₀, B7Exterior.scale_at_zero, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨a,b,_,_,hphase,hnormal,_,hb,_⟩ := depthZero_read C h hp hl (q := w) hq₀ hw
  have hab : b = compressMark lam hp hl a :=
    Prod.ext hphase (Subtype.ext hnormal)
  rw [hW, he, hab] at hb
  exact ⟨a,hb.symm⟩

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)

/-- Every adjusted child point in the original root block lies on its exact compressed mark. -/
theorem oldRoot_inter_child (k : RootPort Q) :
    range (B7Roof.rootBlock Q) ∩ range (childMap h41 G pin K (rootPort Q k)) =
      newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k := by
  let a := rootPort Q k
  let s := theorem42RootSeam Q a
  let C := K.seam s
  let D := theorem42ChildReembeddings h41 G pin
  let F := (adjustedFamily h41 G pin K).child a
  have hm : range F.map ⊆ range (canonical C F.height_pos F.height_lt
      (half_pos Q a) (half_lt_one Q a) (show s.d = 0 from rfl)) :=
    adjustChild_range_canonical G pin C rfl (seamPort_theorem42RootSeam Q a)
      (D.J a) (D.agrees a) (half_pos Q a) (half_lt_one Q a)
  ext y
  constructor
  · rintro ⟨hr,hj⟩
    have hOld : y ∈ range (rootIn Q) ∩ branchSet Q 2 a := ⟨hr,F.range_subset hj⟩
    rw [original_root_branch_overlap k] at hOld
    obtain ⟨p,hp⟩ := hOld
    have hy : s.childMark p = y := (rootAttach_stage Q k p).symm.trans hp
    have hc := hm hj
    rw [← hy] at hc
    obtain ⟨u,hu⟩ := canonical_oldMark C F.height_pos F.height_lt
      (half_pos Q a) (half_lt_one Q a) rfl p hc
    refine ⟨u,?_⟩
    exact (rootAttach_stage Q k _).trans (hu.trans hy)
  · intro hy
    have h := (thinnedRoot G K).adjusted_overlap (half Q) (half_pos Q) (half_lt_one Q) pin
      K.seam D (adjustedFamily h41 G pin K) k
    rw [← h] at hy
    obtain ⟨⟨p,rfl⟩,hj⟩ := hy
    exact ⟨mem_range_self _,hj⟩

/-- On the original root block, avoiding the thinned root also avoids every adjusted child. -/
theorem oldRoot_child_mem_rootMap {x : Stage Q 3} (hr : x ∈ range (B7Roof.rootBlock Q))
    {a : PortIndex Q 0} (hj : x ∈ range (childMap h41 G pin K a)) :
    x ∈ range (rootMap G K) := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  have hm := (Set.ext_iff.mp (oldRoot_inter_child h41 G pin K k) x).1 ⟨hr,hj⟩
  rw [← (thinnedRoot G K).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k] at hm
  exact hm.1

end Poincare4D.B7WholeExterior
