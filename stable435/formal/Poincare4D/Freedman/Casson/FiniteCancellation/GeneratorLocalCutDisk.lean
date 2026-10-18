import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutWindow

/-! Whole-disk recognition for the actual cut local annulus. The Jordan
boundary and the planar frontier are derived in the imported files. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutDisk
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorCompression GeneratorAnnulusCut
open GeneratorLocalCutBoundary GeneratorLocalCutWindow
variable {r : ℝ}

private theorem base_angle_bounds (negative : Bool) (s u : ℝ) (hu : |u|≤r) :
    Real.pi/2-r/2≤(baseHomeomorph negative (s,u)).2 ∧
      (baseHomeomorph negative (s,u)).2≤3*Real.pi/2+r/2 := by
  have hu0 := (abs_le.mp hu).1
  have hu1 := (abs_le.mp hu).2
  cases negative
  · change Real.pi/2-r/2≤Real.pi/2+u/2 ∧ Real.pi/2+u/2≤3*Real.pi/2+r/2
    constructor <;> linarith [Real.pi_pos]
  · change Real.pi/2-r/2≤(negativeBaseMap (s,u)).2 ∧ (negativeBaseMap (s,u)).2≤3*Real.pi/2+r/2
    by_cases hl : s+u/2≤Real.pi/2
    · dsimp only [negativeBaseMap]
      rw [BoundaryLocalFlowbox.graph_left hl]
      constructor <;> linarith [Real.pi_pos]
    · by_cases hh : 3*Real.pi/2≤ s+u/2
      · dsimp only [negativeBaseMap]
        rw [BoundaryLocalFlowbox.graph_right hh]
        constructor <;> linarith [Real.pi_pos]
      · dsimp only [negativeBaseMap]
        rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) (le_of_not_ge hh)]
        constructor <;> linarith

def interiorWitness : Annulus :=
  (⟨gap/2,by constructor <;> linarith [gap_pos]⟩,Circle.exp (3*Real.pi/2))

theorem interiorWitness_not_mem_strip (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : interiorWitness∉range (localStrip negative hr) := by
  rintro ⟨q,he⟩
  have hu : |(q.2:ℝ)|≤r := by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp q.2.property
  have hrGap : r<gap := hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local)
  have hrpi : r<Real.pi := hrGap.trans (by norm_num [gap,portRadius,normalRadius]; linarith [Real.two_le_pi])
  have hs := congrArg (fun p : Annulus => (p.1:ℝ)) he
  change (baseHomeomorph negative (longitudinal negative q.1,(q.2:ℝ))).1=gap/2 at hs
  have hc := congrArg Prod.snd he
  change Circle.exp ((baseHomeomorph negative (longitudinal negative q.1,(q.2:ℝ))).2+
    epsilon negative*weight (baseHomeomorph negative (longitudinal negative q.1,(q.2:ℝ))).1*0)=Circle.exp (3*Real.pi/2) at hc
  simp only [mul_zero,add_zero] at hc
  have hb := base_angle_bounds negative (longitudinal negative q.1) q.2 hu
  have hφ := Circle.exp_injOn_Icc (a:=Real.pi/2-r/2) (b:=3*Real.pi/2+r/2) (by linarith)
    hb (⟨by linarith [Real.pi_pos],by linarith⟩ : 3*Real.pi/2∈Icc _ _) hc
  have heq : baseHomeomorph negative (longitudinal negative q.1,(q.2:ℝ))=(gap/2,3*Real.pi/2) := Prod.ext hs hφ
  have hi := congrArg (baseHomeomorph negative).symm heq
  rw [(baseHomeomorph negative).symm_apply_apply] at hi
  have hun := congrArg Prod.snd hi
  cases negative
  · change (q.2:ℝ)=2*(3*Real.pi/2)-Real.pi at hun
    linarith [(abs_le.mp hu).2,Real.pi_pos]
  · change (q.2:ℝ)=3*Real.pi/2+gap/2-BoundaryLocalFlowbox.graph (3*Real.pi/2-gap/2) at hun
    have h0 : Real.pi/2≤3*Real.pi/2-gap/2 := by
      norm_num [gap,portRadius,normalRadius]
      linarith [Real.two_le_pi]
    have h1 : 3*Real.pi/2-gap/2≤3*Real.pi/2 := by linarith [gap_pos]
    rw [BoundaryLocalFlowbox.graph_middle h0 h1] at hun
    linarith [(abs_le.mp hu).2]

def witness (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : LocalKept negative hr :=
  ⟨interiorWitness,by
    intro h
    obtain ⟨q,_,he⟩ := (annulus_mem_openTube_iff negative hr hstrip _).mp h
    exact interiorWitness_not_mem_strip negative hr0 hr ⟨q,he⟩⟩

theorem witness_not_mem_boundaryCurveSet (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    planeMap negative hr0 hr (witness negative hr0 hr hstrip)∉boundaryCurveSet negative hr0 hr hstrip := by
  intro h
  rcases h with ⟨t,ht⟩|((⟨t,ht⟩|⟨t,ht⟩)|⟨t,ht⟩)
  · have he := (isClosedEmbedding_planeMap negative hr0 hr).injective ht
    exact interiorWitness_not_mem_strip negative hr0 hr ⟨_,congrArg Subtype.val he⟩
  · have he := (isClosedEmbedding_planeMap negative hr0 hr).injective ht
    have hs := congrArg (fun p : LocalKept negative hr=>(p.val.1:ℝ)) he
    change gap=gap/2 at hs
    linarith [gap_pos]
  · have he := (isClosedEmbedding_planeMap negative hr0 hr).injective ht
    exact interiorWitness_not_mem_strip negative hr0 hr ⟨_,congrArg Subtype.val he⟩
  · have he := (isClosedEmbedding_planeMap negative hr0 hr).injective ht
    have hs := congrArg (fun p : LocalKept negative hr=>(p.val.1:ℝ)) he
    change -gap=gap/2 at hs
    linarith [gap_pos]

theorem nonempty_interior_planeMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    (interior (range (planeMap negative hr0 hr))).Nonempty := by
  let p := witness negative hr0 hr hstrip
  refine ⟨planeMap negative hr0 hr p,?_⟩
  by_contra h
  have hf : planeMap negative hr0 hr p∈frontier (range (planeMap negative hr0 hr)) :=
    ⟨subset_closure (mem_range_self p),h⟩
  exact witness_not_mem_boundaryCurveSet negative hr0 hr hstrip
    (frontier_planeMap_subset negative hr0 hr hstrip hf)


private theorem region_choice {D U : Set Schoenflies.Plane}
    (hD : IsClosed D) (hU : IsPreconnected U) (hfront : Disjoint U (frontier D)) :
    U⊆interior D ∨ U⊆Dᶜ := by
  apply hU.subset_or_subset isOpen_interior hD.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hxd : x∈D
  · exact Or.inl (by
      by_contra hi
      exact disjoint_left.mp hfront hx ⟨hD.closure_eq.symm ▸ hxd,hi⟩)
  · exact Or.inr hxd

private theorem compact_eq_closed_jordan_region {D J : Set Schoenflies.Plane}
    (hD : IsCompact D) (hJ : Schoenflies.IsJordanCurve J)
    (hfront : frontier D⊆J) (hx : ∃x∈D,x∉J) : D=closure (Schoenflies.inside J) := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hout : Schoenflies.outside J⊆Dᶜ := by
    rcases region_choice hD.isClosed hsep.isConnected_outside.isPreconnected
      (disjoint_left.mpr (fun x hx hfr=>Schoenflies.outside_subset_compl hx (hfront hfr))) with h|h
    · exact False.elim (hsep.not_isBounded_outside (hD.isBounded.subset (h.trans interior_subset)))
    · exact h
  obtain ⟨x,hxD,hxJ⟩ := hx
  have hxparts : x∈Schoenflies.inside J ∪ Schoenflies.outside J := by
    rw [Schoenflies.inside_union_outside]
    exact hxJ
  have hxin : x∈Schoenflies.inside J := hxparts.resolve_right (fun ho=>hout ho hxD)
  have hin : Schoenflies.inside J⊆interior D := by
    rcases region_choice hD.isClosed hsep.isConnected_inside.isPreconnected
      (disjoint_left.mpr (fun x hx hfr=>Schoenflies.inside_subset_compl hx (hfront hfr))) with h|h
    · exact h
    · exact False.elim (h hxin hxD)
  apply Subset.antisymm
  · intro y hy
    by_cases hyJ : y∈J
    · exact frontier_subset_closure (hsep.frontier_inside.symm ▸ hyJ)
    · have hyparts : y∈Schoenflies.inside J ∪ Schoenflies.outside J := by
        rw [Schoenflies.inside_union_outside]
        exact hyJ
      exact subset_closure (hyparts.resolve_right (fun ho=>hout ho hy))
  · exact closure_minimal (hin.trans interior_subset) hD.isClosed

/-- Actual Jordan-domain recognition, with all four boundary arcs retained.
No abstract disk or surface-classification hypothesis is used. -/
theorem exists_plane_straightening (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    ∃F : Schoenflies.Plane ≃ₜ Schoenflies.Plane,
      F '' closedBall (0:Schoenflies.Plane) 1=range (planeMap negative hr0 hr) ∧
      F '' sphere (0:Schoenflies.Plane) 1=boundaryCurveSet negative hr0 hr hstrip := by
  let D := range (planeMap negative hr0 hr)
  let J := boundaryCurveSet negative hr0 hr hstrip
  have hD : IsCompact D := isCompact_range (planeMap negative hr0 hr).continuous
  have hJ : Schoenflies.IsJordanCurve J := isJordanCurve_boundaryCurveSet negative hr0 hr hstrip
  have heq : D=closure (Schoenflies.inside J) :=
    compact_eq_closed_jordan_region hD hJ (frontier_planeMap_subset negative hr0 hr hstrip)
      ⟨_,mem_range_self (witness negative hr0 hr hstrip),witness_not_mem_boundaryCurveSet negative hr0 hr hstrip⟩
  have hcircle : Schoenflies.IsJordanCurve (sphere (0:Schoenflies.Plane) 1) := by
    simpa using PlanarJordan.isJordanCurve_image_sphere (Homeomorph.refl Schoenflies.Plane) 0 (by norm_num : (0:ℝ)<1)
  obtain ⟨e⟩ := hcircle.homeomorph hJ
  let j : sphere (0:Schoenflies.Plane) 1→Schoenflies.Plane := fun x=>(e x).val
  have hj : IsClosedEmbedding j := hJ.isClosed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  have hrange : range j=J := by
    rw [show j=Subtype.val ∘ e by rfl,range_comp,e.surjective.range_eq,image_univ,Subtype.range_coe]
  obtain ⟨F,hF,_,hclosed⟩ := PlanarJordan.exists_homeomorph_extending_circle_embedding_image_ball hj.isEmbedding
  refine ⟨F,?_,?_⟩
  · rw [hrange,←heq] at hclosed
    exact hclosed
  · rw [show sphere (0:Schoenflies.Plane) 1=range (Subtype.val : sphere (0:Schoenflies.Plane) 1→Schoenflies.Plane) from Subtype.range_coe.symm,
      ←range_comp]
    exact (show F ∘ Subtype.val=j from funext hF) ▸ hrange

def planeStraightening (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Schoenflies.Plane ≃ₜ Schoenflies.Plane :=
  (exists_plane_straightening negative hr0 hr hstrip).choose

theorem planeStraightening_closedBall (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    planeStraightening negative hr0 hr hstrip '' closedBall (0:Schoenflies.Plane) 1=range (planeMap negative hr0 hr) :=
  (exists_plane_straightening negative hr0 hr hstrip).choose_spec.1

theorem planeStraightening_sphere (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    planeStraightening negative hr0 hr hstrip '' sphere (0:Schoenflies.Plane) 1=boundaryCurveSet negative hr0 hr hstrip :=
  (exists_plane_straightening negative hr0 hr hstrip).choose_spec.2

/-- The ENTIRE actual local remainder, including its two port arcs and
its two retained generator seams, is a genuine closed two-disk. -/
def localDiskHomeomorph (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    LocalKept negative hr ≃ₜ closedBall (0:Schoenflies.Plane) 1 :=
  (isClosedEmbedding_planeMap negative hr0 hr).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (planeStraightening_closedBall negative hr0 hr hstrip).symm).trans
      ((planeStraightening negative hr0 hr hstrip).image (closedBall (0:Schoenflies.Plane) 1)).symm)

theorem localDiskHomeomorph_boundary_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : LocalKept negative hr) :
    (localDiskHomeomorph negative hr0 hr hstrip p).val∈sphere (0:Schoenflies.Plane) 1 ↔
      planeMap negative hr0 hr p∈boundaryCurveSet negative hr0 hr hstrip := by
  change (planeStraightening negative hr0 hr hstrip).symm (planeMap negative hr0 hr p)∈sphere (0:Schoenflies.Plane) 1 ↔ _
  rw [←planeStraightening_sphere negative hr0 hr hstrip]
  constructor
  · intro hp
    exact ⟨_,hp,(planeStraightening negative hr0 hr hstrip).apply_symm_apply _⟩
  · rintro ⟨x,hx,he⟩
    rw [←he,(planeStraightening negative hr0 hr hstrip).symm_apply_apply]
    exact hx

end Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutDisk
