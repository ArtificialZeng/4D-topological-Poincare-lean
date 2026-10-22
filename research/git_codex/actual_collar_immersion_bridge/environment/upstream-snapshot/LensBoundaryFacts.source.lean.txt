import CollarInsertionTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped unitInterval
namespace Poincare4D.CollarFillingInsertion
open WholeWhitneyCollar WhiskeredWhitney ActualWhitneyCircle

/-- Reuse C3's actual quotient homeomorphism, retaining its square equation
as well as the original circleTime/branch comparison at every edge point. -/
theorem comparison_with_square : ∃ E : Lens ≃ₜ ClosedDisk,
    BoundaryComparison E ∧ ∀ p : Square, E (squareLens p)=squareDisk p := by
  obtain ⟨E,he⟩ := exists_lens_disk_comparison
  refine ⟨E,⟨?_,?_⟩,he⟩
  · intro t
    refine ⟨semicirclePoint t true,?_,circleTime_semicirclePoint t true,Real.sqrt_nonneg _⟩
    have hh : squareLens (t,0)=lensDiam t := by
      apply Subtype.ext; simp [squareLens,lensDiam,WholeWhitneyCollar.diam]
    rw [←hh,he]
    apply Subtype.ext
    norm_num [squareDisk,semicirclePoint]
  · intro t
    refine ⟨semicirclePoint t false,?_,circleTime_semicirclePoint t false,
      neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
    have hh : squareLens (t,1)=lensUpper t := by apply Subtype.ext; simp [squareLens,lensUpper,upper]
    rw [←hh,he]
    apply Subtype.ext
    norm_num [squareDisk,semicirclePoint]

theorem isClosed_lens : IsClosed lens := by
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (continuous_fst.mul (continuous_const.sub continuous_fst))))

/-- Complete frontier characterization, including both vertices. -/
theorem lens_frontier_iff (z : Lens) : z.val∈frontier lens ↔
    z.val.2=0 ∨ z.val.2=z.val.1*(1-z.val.1) := by
  constructor
  · intro hz
    by_contra hn
    obtain ⟨hn0,hn1⟩ := not_or.mp hn
    have hy0 : 0<z.val.2 := lt_of_le_of_ne z.property.2.1 (Ne.symm hn0)
    have hy1 : z.val.2<z.val.1*(1-z.val.1) :=
      lt_of_le_of_ne z.property.2.2 hn1
    have hx0 : 0<z.val.1 := by nlinarith [z.property.1.1,z.property.1.2,z.property.2.2]
    have hx1 : z.val.1<1 := by nlinarith [z.property.1.1,z.property.1.2,z.property.2.2]
    let V : Set Plane := {w | 0<w.1 ∧ w.1<1 ∧ 0<w.2 ∧ w.2<w.1*(1-w.1)}
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd (continuous_fst.mul (continuous_const.sub continuous_fst)))))
    have hVs : V⊆lens := by
      intro w hw
      exact ⟨⟨hw.1.le,hw.2.1.le⟩,hw.2.2.1.le,hw.2.2.2.le⟩
    exact hz.2 (interior_maximal hVs hVo ⟨hx0,hx1,hy0,hy1⟩)
  · intro hz
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure z.property,?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hz with hz | hz
    · refine ⟨(z.val.1,z.val.2-ε/2),?_,?_⟩
      · intro hh
        have hnonneg := hh.2.1
        change 0≤z.val.2-ε/2 at hnonneg
        linarith
      · have hd : dist (z.val.1,z.val.2-ε/2) z.val=ε/2 := by
          simp [Prod.dist_eq,abs_of_pos hε,show 0≤ε/2 by linarith]
        rw [dist_comm,hd]
        linarith
    · refine ⟨(z.val.1,z.val.2+ε/2),?_,?_⟩
      · intro hh
        have hupper := hh.2.2
        change z.val.2+ε/2≤z.val.1*(1-z.val.1) at hupper
        linarith
      · have hd : dist (z.val.1,z.val.2+ε/2) z.val=ε/2 := by
          simp [Prod.dist_eq,abs_of_pos hε,show 0≤ε/2 by linarith]
        rw [dist_comm,hd]
        linarith

theorem frontier_lens_edges {z : Plane} (hz : z∈frontier lens) :
    ∃ t : unitInterval, z=(lensDiam t).val ∨ z=(lensUpper t).val := by
  have hmem : z∈lens := isClosed_lens.closure_eq ▸ hz.1
  let w : Lens := ⟨z,hmem⟩
  let t : unitInterval := ⟨z.1,hmem.1⟩
  refine ⟨t,?_⟩
  rcases (lens_frontier_iff w).mp hz with hl | hr
  · exact Or.inl (Prod.ext rfl hl)
  · exact Or.inr (Prod.ext rfl hr)

theorem squareDisk_boundary_frontier (p : Square) (hn : ‖(squareDisk p).val‖=1) :
    (squareLens p).val∈frontier lens := by
  apply (lens_frontier_iff _).mpr
  let x : ℝ := 2*p.1.val-1
  let w : ℝ := p.1.val*(1-p.1.val)
  let k : ℝ := Real.sqrt (1-x^2)
  have hw : 0≤1-x^2 := by dsimp [x]; nlinarith [p.1.property.1,p.1.property.2]
  have hk : k^2=4*w := by dsimp [k]; rw [Real.sq_sqrt hw]; dsimp [x,w]; ring
  have hb : x^2+4*w=1 := by dsimp [x,w]; ring
  have hnorm : x^2+((1-2*p.2.val)*k)^2=1 := by
    have hh := congrArg (fun q : ℝ => q^2) hn
    rw [←Complex.normSq_eq_norm_sq] at hh
    simp only [squareDisk,Complex.normSq_mk,one_pow] at hh
    dsimp [x,k]
    nlinarith only [hh]
  rw [mul_pow,hk] at hnorm
  have hprod : (p.2.val*(1-p.2.val))*w=0 := by nlinarith [hnorm,hb]
  rcases mul_eq_zero.mp hprod with hu | hw0
  · rcases mul_eq_zero.mp hu with hu0 | hu1
    · left
      change p.2.val*w=0
      rw [hu0,zero_mul]
    · right
      have hu : p.2.val=1 := by linarith
      change p.2.val*w=w
      rw [hu,one_mul]
  · left
    change p.2.val*w=0
    rw [hw0,mul_zero]

theorem comparison_boundary_inverse (E : Lens ≃ₜ ClosedDisk)
    (he : ∀ p : Square, E (squareLens p)=squareDisk p)
    (z : ClosedDisk) (hz : ‖z.val‖=1) : (E.symm z).val∈frontier lens := by
  obtain ⟨p,hp⟩ := squareLens_surjective (E.symm z)
  have hd : squareDisk p=z := by rw [←he,hp,E.apply_symm_apply]
  rw [←hp]
  exact squareDisk_boundary_frontier p (by rwa [hd])

theorem comparison_frontier_norm (E : Lens ≃ₜ ClosedDisk) (hE : BoundaryComparison E)
    (z : Lens) (hz : z.val∈frontier lens) : ‖(E z).val‖=1 := by
  obtain ⟨t,ht | ht⟩ := frontier_lens_edges hz
  · have he : z=lensDiam t := Subtype.ext ht
    obtain ⟨w,hw,_,_⟩ := hE.1 t
    rw [he,hw]
    exact w.norm_coe
  · have he : z=lensUpper t := Subtype.ext ht
    obtain ⟨w,hw,_,_⟩ := hE.2 t
    rw [he,hw]
    exact w.norm_coe

end Poincare4D.CollarFillingInsertion
