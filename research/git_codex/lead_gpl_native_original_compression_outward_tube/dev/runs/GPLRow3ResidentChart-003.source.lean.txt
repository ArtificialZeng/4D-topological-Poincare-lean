import GPLOriginalInwardTorusStrip
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- On the resident part of the finite complement, the original inward
strip is a relative chart with open target and literal original coordinates. -/
def row3ResidentChart (Q : LevelTree) (a : PortIndex Q 1) :
    {p : row3InwardStrip // row3InwardStripMap Q a p ∈ interior (range (row3InwardStripMap Q a))}
      ≃ₜ (interior (range (row3InwardStripMap Q a)) : Set (Complement Q)) := by
  let f := row3InwardStripMap Q a
  let e := (row3InwardStrip_embedding Q a).toHomeomorph
  let H : interior (range f) → range f := Set.inclusion interior_subset
  have hH : Continuous H := continuous_subtype_val.subtype_mk _
  have hr (y : interior (range f)) : f (e.symm (H y)) = y.val :=
    congrArg Subtype.val (e.apply_symm_apply (H y))
  have hmem (y : interior (range f)) : f (e.symm (H y)) ∈ interior (range f) := by
    rw [hr]
    exact y.property
  refine {
    toFun := fun p => ⟨f p.val,p.property⟩
    invFun := fun y => ⟨e.symm (H y),hmem y⟩
    left_inv := ?_
    right_inv := fun y => Subtype.ext (hr y)
    continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp hH).subtype_mk hmem }
  intro p
  apply Subtype.ext
  exact e.symm_apply_apply p.val

@[simp] theorem row3ResidentChart_apply (Q : LevelTree) (a : PortIndex Q 1)
    (p : {p : row3InwardStrip // row3InwardStripMap Q a p ∈ interior (range (row3InwardStripMap Q a))}) :
    (row3ResidentChart Q a p).val = row3InwardStripMap Q a p.val := rfl

/-- Every compact subset of the resident strip has a common positive
width relative to the same normalized source. -/
theorem row3Resident_uniform_width (Q : LevelTree) (a : PortIndex Q 1)
    (K : Set row3InwardStrip) (hK : IsCompact K)
    (h : K ⊆ row3InwardStripMap Q a ⁻¹' interior (range (row3InwardStripMap Q a))) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆
      row3InwardStripMap Q a ⁻¹' interior (range (row3InwardStripMap Q a)) :=
  hK.exists_cthickening_subset_open
    (isOpen_interior.preimage (row3InwardStripMap Q a).continuous) h

/-- The matched face point has no Euclidean open chart at all in the
finite complement. The original coordinate inverse puts any hypothetical
open chart inside the closed unit disk in the first coordinate. -/
theorem row3Rim_no_open_chart_of_resident {Q : LevelTree} (a : PortIndex Q 1) (u w : S1)
    (hx : row3InwardStripMap Q a (row3StripTorusPoint u w) ∈
      interior (range (row3InwardStripMap Q a)))
    (c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q)) :
    row3InwardStripMap Q a (row3StripTorusPoint u w) ∉ c.target := by
  intro hc
  let f := row3InwardStripMap Q a
  let p := row3StripTorusPoint u w
  let V := interior (range f)
  let U := c.source ∩ c ⁻¹' V
  have hU : IsOpen U := c.isOpen_inter_preimage isOpen_interior
  let q := c.symm (f p)
  have hq : q ∈ U := ⟨c.map_target hc, by
    change c (c.symm (f p)) ∈ V
    rw [c.right_inv hc]
    exact hx⟩
  let e := row3ResidentChart Q a
  let g (v : U) : ℂ × ℂ := (e.symm ⟨c v.val,v.property.2⟩).val.val
  have hcv : Continuous (fun v : U => c v.val) :=
    (c.continuousOn.mono inter_subset_left).domRestrict
  have hg : Continuous g :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (hcv.subtype_mk _)))
  have hginj : Function.Injective g := by
    intro x y h
    have h' : e.symm ⟨c x.val,x.property.2⟩ = e.symm ⟨c y.val,y.property.2⟩ :=
      Subtype.ext (Subtype.ext h)
    exact Subtype.ext (c.injOn x.property.1 y.property.1
      (congrArg Subtype.val (e.symm.injective h')))
  classical
  let g' : ℂ × ℂ → ℂ × ℂ := fun v => if h : v ∈ U then g ⟨v,h⟩ else 0
  have hgr (v : U) : g' v.val = g v := by simp [g',v.property]
  have hg' : ContinuousOn g' U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr (fun v => (hgr v).symm)
  have hi : InjOn g' U := by
    intro x hx' y hy' h
    exact congrArg Subtype.val (hginj ((hgr ⟨x,hx'⟩).symm.trans (h.trans (hgr ⟨y,hy'⟩))))
  have hopen : IsOpen (g' '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hg' hi
  have hp : p.val ∈ g' '' U := by
    refine ⟨q,hq,?_⟩
    rw [hgr ⟨q,hq⟩]
    change (e.symm ⟨c q,_⟩).val.val = p.val
    have he : (⟨c q,hq.2⟩ : V) = e ⟨p,hx⟩ := Subtype.ext (c.right_inv hc)
    rw [he,e.symm_apply_apply]
  let ray : ℝ → ℂ × ℂ := fun t => (t • (u : ℂ),(w : ℂ))
  have hRay : Continuous ray := (continuous_id.smul continuous_const).prodMk continuous_const
  have h1 : ray 1 = p.val := by simp [ray,p,row3StripTorusPoint]
  have hOpen := hopen.preimage hRay
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hOpen 1 (show ray 1 ∈ g' '' U from h1.symm ▸ hp)
  let t : ℝ := 1 + ε / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have hball : t ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, show t - 1 = ε / 2 by dsimp [t]; ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨v,hv,heq⟩ := hsub hball
  rw [hgr ⟨v,hv⟩] at heq
  have hnorm := (e.symm ⟨c v,hv.2⟩).val.property.1
  change ‖(g ⟨v,hv⟩).1‖ ≤ 1 at hnorm
  rw [heq] at hnorm
  change ‖t • (u : ℂ)‖ ≤ 1 at hnorm
  rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one,
    Real.norm_of_nonneg (by linarith)] at hnorm
  exact (not_le_of_gt ht) hnorm

end Poincare4D.Thm51Rows34
