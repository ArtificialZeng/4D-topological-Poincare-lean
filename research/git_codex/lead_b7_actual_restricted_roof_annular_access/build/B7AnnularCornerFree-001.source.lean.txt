import B7RestrictedRoofRelative
import B7OutsideMarkedPaths
import B7RoofPositiveFaceAdjunction
import Mathlib.Analysis.Convex.PathConnected

/-! Paths in the actual positive face with the old negative corner removed. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval Function
open scoped ContinuousMap
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContract (PositiveBoundary negativeFace)
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open FiniteKinkPorts (outerRadius bandRadius outsideBase outer_band_mem_base)
open B7PositiveRoot
open B7WholeExterior (negativeCorner)
open DifferentialGeometry.Topology

def cornerFree (Q : LevelTree) := B7Roof.positiveFace Q \ negativeCorner Q

private theorem outer_band_lt (n : ℕ) : bandRadius n < outerRadius n := by
  unfold bandRadius outerRadius
  linarith

private theorem outer_band_pos (n : ℕ) : 0 < bandRadius n := by
  unfold bandRadius outerRadius
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def clipBase {n : ℕ} (r : ℝ) (hr : bandRadius n ≤ r) (hR : r < outerRadius n)
    (p : FiniteKinkPorts.Base n) : FiniteKinkPorts.Base n := by
  let z : Plane := p.val
  let c := r / max r ‖z‖
  have hpos : 0 < r := (outer_band_pos n).trans_le hr
  refine ⟨c • z,?_⟩
  by_cases hz : ‖z‖ ≤ r
  · have hc : c = 1 := by dsimp [c]; rw [max_eq_left hz,div_self hpos.ne']
    simpa only [hc, one_smul] using p.property
  · have hc : c = r / ‖z‖ := by dsimp [c]; rw [max_eq_right (le_of_not_ge hz)]
    have hp : 0 < ‖z‖ := hpos.trans (lt_of_not_ge hz)
    have hn : ‖c • z‖ = r := by
      rw [hc,norm_smul,Real.norm_of_nonneg (div_nonneg hpos.le hp.le),div_mul_cancel₀ _ hp.ne']
    exact outer_band_mem_base (by rw [hn]; exact hR.le) (by rwa [hn])

private theorem continuous_clipBase {n : ℕ} (r : ℝ) (hr : bandRadius n ≤ r) (hR : r < outerRadius n) :
    Continuous (clipBase r hr hR) := by
  apply Continuous.subtype_mk
  have hp : 0 < r := (outer_band_pos n).trans_le hr
  have hd : Continuous (fun p : FiniteKinkPorts.Base n => r / max r ‖p.val‖) :=
    continuous_const.div (continuous_const.max continuous_subtype_val.norm)
      (fun p => (hp.trans_le (le_max_left r ‖p.val‖)).ne')
  exact hd.smul continuous_subtype_val

private theorem clipBase_norm {n : ℕ} (r : ℝ) (hr : bandRadius n ≤ r) (hR : r < outerRadius n)
    (p : FiniteKinkPorts.Base n) : ‖(clipBase r hr hR p).val‖ ≤ r := by
  have hp := (outer_band_pos n).trans_le hr
  change ‖(r / max r ‖p.val‖) • p.val‖ ≤ r
  have hm := hp.trans_le (le_max_left r ‖p.val‖)
  have hn := div_nonneg hp.le hm.le
  rw [norm_smul, Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (le_max_right r ‖p.val‖) hn).trans_eq (div_mul_cancel₀ _ hm.ne')

private theorem clipBase_fixed {n : ℕ} (r : ℝ) (hr : bandRadius n ≤ r) (hR : r < outerRadius n)
    (p : FiniteKinkPorts.Base n) (hp : ‖p.val‖ ≤ r) : clipBase r hr hR p = p := by
  apply Subtype.ext
  change (r / max r ‖p.val‖) • p.val = p.val
  rw [max_eq_left hp,div_self ((outer_band_pos n).trans_le hr).ne',one_smul]

variable {n : ℕ}

private theorem outside_negative_iff (s : Fin n → Bool) (p : OutsideRim n) :
    (outsideToPositive s p).val ∈ negativeFace s ↔ ‖p.1.val‖ = outerRadius n := by
  change FiniteKinkPlumbing.outsideInclusion s (outsideRimIn p) ∈ range (FiniteCorrectedOuterMark.correctedMark s) ↔ _
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  constructor
  · rintro ⟨q,hq⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective hq
    have he := congrArg (fun x : FiniteKinkPorts.Outside n => ‖x.1.val‖) h
    exact he.symm.trans (mem_sphere_zero_iff_norm.mp q.1.property)
  · intro h
    let q : FiniteKinkPorts.OuterTorus n :=
      (⟨p.1.val,mem_sphere_zero_iff_norm.mpr h⟩,(outsideRimIn p).2)
    exact ⟨q,rfl⟩

private theorem attachOutside_norm_lt (a : BoundaryTrace n) :
    ‖(attachOutside a).1.val‖ < outerRadius n := by
  have h := FiniteKinkPorts.port_base_norm_le a.1 a.2.1
  change ‖FiniteKinkPorts.center a.1 + (a.2.1 : Plane)‖ < outerRadius n
  unfold outerRadius
  linarith

private theorem cell_off_negative (s : Fin n → Bool) (p : BoundaryCells n) :
    (cellToPositive s p).val ∉ negativeFace s := by
  intro hx
  change (cellToPositive s p).val ∈ range (FiniteCorrectedOuterMark.correctedMark s) at hx
  rw [FiniteCorrectedOuterMark.range_correctedMark] at hx
  obtain ⟨q,hq⟩ := hx
  have hnormal : ‖q.2.val‖ = normalRadius := by
    apply (BlockSpineConstruction.positive_outside_iff s (FiniteKinkPorts.outerMark q)).1
    rw [show FiniteKinkPlumbing.outsideInclusion s (FiniteKinkPorts.outerMark q) =
      (cellToPositive s p).val from hq]
    exact (cellToPositive s p).property
  let v : OutsideRim n := ((FiniteKinkPorts.outerMark q).1,⟨q.2.val,mem_sphere_zero_iff_norm.mpr hnormal⟩)
  have hv : cellToPositive s p = outsideToPositive s v := Subtype.ext hq.symm
  obtain ⟨a,_,ha⟩ := (cell_eq_outside_iff s p v).1 hv
  have hvn : ‖v.1.val‖ = outerRadius n := mem_sphere_zero_iff_norm.mp q.1.property
  exact (attachOutside_norm_lt a).ne (ha.symm ▸ hvn)

private def blockCarrier (s : Fin n → Bool) : Set (PositiveBoundary s) :=
  {p | p.val ∉ negativeFace s}

private theorem outside_join (s : Fin n → Bool) (p q : OutsideRim n)
    (hp : ‖p.1.val‖ < outerRadius n) (hq : ‖q.1.val‖ < outerRadius n) :
    JoinedIn (blockCarrier s) (outsideToPositive s p) (outsideToPositive s q) := by
  have hm : max (bandRadius n) (max ‖p.1.val‖ ‖q.1.val‖) < outerRadius n :=
    max_lt (outer_band_lt n) (max_lt hp hq)
  obtain ⟨r,hr,hR⟩ := exists_between hm
  have hb : bandRadius n ≤ r := (le_max_left _ _).trans hr.le
  let f : OutsideRim n → OutsideRim n := fun x => (clipBase r hb hR x.1,x.2)
  have hf : Continuous f := ((continuous_clipBase r hb hR).comp continuous_fst).prodMk continuous_snd
  have pfix : f p = p := Prod.ext (clipBase_fixed r hb hR p.1
    ((le_max_left _ _).trans ((le_max_right _ _).trans hr.le))) rfl
  have qfix : f q = q := Prod.ext (clipBase_fixed r hb hR q.1
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr.le))) rfl
  let := outsideRim_pathConnected n
  let γ : Path p q := PathConnectedSpace.somePath p q
  refine ⟨((γ.map ((continuous_outsideToPositive s).comp hf))).cast
    (congrArg (outsideToPositive s) pfix.symm) (congrArg (outsideToPositive s) qfix.symm),?_⟩
  intro t
  rw [Path.cast_coe]
  change (outsideToPositive s (f (γ t))).val ∉ negativeFace s
  exact fun he => ((clipBase_norm r hb hR (γ t).1).trans_lt hR).ne ((outside_negative_iff s _).1 he)

private theorem block_to_outside (s : Fin n → Bool) (p : PositiveBoundary s)
    (hp : p ∈ blockCarrier s) :
    ∃ q : OutsideRim n, ‖q.1.val‖ < outerRadius n ∧
      JoinedIn (blockCarrier s) p (outsideToPositive s q) := by
  obtain ⟨a,rfl⟩ := (positiveBoundaryAdjunction s).surjective p
  obtain ⟨x,rfl⟩ := Quot.exists_rep a
  cases x with
  | inr q =>
    change outsideToPositive s q ∈ blockCarrier s at hp
    refine ⟨q,lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.property.1) ?_, JoinedIn.refl hp⟩
    exact fun h => hp ((outside_negative_iff s q).2 h)
  | inl p =>
    rcases p with ⟨k,x⟩
    let y : TorusCylinder := (x.1,0)
    have he : y ∈ range (cylinderEnd (s k) false) := by
      rw [range_cylinderEnd]
      rfl
    obtain ⟨v,hv⟩ := he
    let a : BoundaryTrace n := ⟨(k,false),v⟩
    have ha : attachCell s a = ⟨k,y⟩ := congrArg (Sigma.mk k) hv
    have hg : cellToPositive s ⟨k,y⟩ = outsideToPositive s (attachOutside a) := by
      rw [← ha,boundary_coherence]
    refine ⟨attachOutside a,attachOutside_norm_lt a,?_⟩
    change JoinedIn (blockCarrier s) (cellToPositive s ⟨k,x⟩) (outsideToPositive s (attachOutside a))
    rw [← hg]
    let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    let γ : Path x y := (Path.refl x.1).prod (PathConnectedSpace.somePath x.2 (0 : I))
    let f := fun z : TorusCylinder => cellToPositive s ⟨k,z⟩
    have hf : Continuous f := (continuous_cellToPositive s).comp
      (continuous_sigmaMk (i := k))
    exact ⟨γ.map hf,fun t => cell_off_negative s ⟨k,γ t⟩⟩

private theorem block_join (s : Fin n → Bool) {p q : PositiveBoundary s}
    (hp : p ∈ blockCarrier s) (hq : q ∈ blockCarrier s) :
    JoinedIn (blockCarrier s) p q := by
  obtain ⟨u,hu,hpu⟩ := block_to_outside s p hp
  obtain ⟨v,hv,hqv⟩ := block_to_outside s q hq
  exact hpu.trans ((outside_join s u v hu hv).trans hqv.symm)

theorem cornerFree_join (Q : LevelTree) {x y : PlacementContractR3.Stage Q 3}
    (hx : x ∈ cornerFree Q) (hy : y ∈ cornerFree Q) :
    JoinedIn (cornerFree Q) x y := by
  obtain ⟨p,hp,rfl⟩ := hx.1
  obtain ⟨q,hq,rfl⟩ := hy.1
  let u : PositiveBoundary (B7Roof.sign Q) := ⟨p,hp⟩
  let v : PositiveBoundary (B7Roof.sign Q) := ⟨q,hq⟩
  have hu : u ∈ blockCarrier (B7Roof.sign Q) := fun h => hx.2 ⟨p,⟨hp,h⟩,rfl⟩
  have hv : v ∈ blockCarrier (B7Roof.sign Q) := fun h => hy.2 ⟨q,⟨hq,h⟩,rfl⟩
  let f := fun a : PositiveBoundary (B7Roof.sign Q) => B7Roof.rootBlock Q a.val
  have hf : Continuous f := (B7Roof.rootBlock Q).continuous.comp continuous_subtype_val
  refine ((block_join (B7Roof.sign Q) hu hv).map hf.continuousOn).mono ?_
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨⟨a.val,a.property,rfl⟩,?_⟩
  rintro ⟨b,hb,he⟩
  exact ha ((B7Roof.rootBlock_embedding Q).injective he ▸ hb.2)

end Poincare4D.B7AnnularAccess
