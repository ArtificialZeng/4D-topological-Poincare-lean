import Poincare4DModern.Core.OAI_P1C_TorusMeridianFills4D

/-! Parallel copies of one actual transverse torus product.
Generator filling disks are allowed to meet one another. A mother
generator fill only needs to miss all slices in a chosen infinite
good-normal-offset set; its attaching/core transport can use
unselected normal offsets. This implements the relative cap
transport in a connected two-dimensional parameter disk minus
finitely many marked offsets. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Distinct normal slices of an injective torus product are disjoint,
including their full torus images. Every actual mother generator
nullhomotopy transports to any selected slice along a path of normal
parameters avoiding the *other* chosen slices.

This supplies exactly the relative generator transport field of
TorusFillings, without asserting disjointness of the transported
generator fillings themselves. The good set P is a genuine geometric
clearance condition on the mother caps, not an assumption of
mutually disjoint meridian supports. -/
theorem exists_parallelTori_with_relativeGenerators_P1C
    {J : Type} [Finite J]
    {V W : Set complexTwoSpace}
    (χ : twoTorus × coordinatePlane → complexTwoSpace)
    (χcont : ContinuousOn χ (univ ×ˢ ball (0 : coordinatePlane) 1))
    (χinj : InjOn χ (univ ×ˢ ball (0 : coordinatePlane) 1))
    (P : Set coordinatePlane) (inf : P.Infinite)
    (Psub : P ⊆ ball (0 : coordinatePlane) 1) (Pzero : 0 ∉ P)
    (square : ∀ v ∈ ball (0 : coordinatePlane) 1,
      PuncturedSquareData V W (fun t => χ (t,v)))
    (genClear : ∀ v ∈ ball (0 : coordinatePlane) 1,
      ∀ (i : TorusFactor) t, χ (i.coordinateCircle t,v) ∈ V \ W)
    (mother : ∀ i : TorusFactor,
      TrivialBoundaryTransport
        ((V \ W) \ ⋃ v ∈ P, torusImage (fun t => χ (t,v)))
        ((fun t => χ (t,0)) ∘ i.coordinateCircle)) :
    ∃ v : J → coordinatePlane, Injective v ∧ (∀ j, v j ∈ P) ∧
      (∀ j, PuncturedSquareData V W (fun t => χ (t,v j))) ∧
      Pairwise (Disjoint on fun j => torusImage (fun t => χ (t,v j))) ∧
      (∀ j (i : TorusFactor), TrivialBoundaryTransport
        (availableOpenSet (V \ W)
          (fun k => torusImage (fun t => χ (t,v k))) j)
        ((fun t => χ (t,v j)) ∘ i.coordinateCircle)) := by
  obtain ⟨v,hv,hvP⟩ := exists_distinct_representatives
    (s := (univ : Set J)) finite_univ (fun _ _ => inf) finite_empty
  have vp (j : J) : v j ∈ P := (hvP j trivial).1
  have vb (j : J) : v j ∈ ball (0 : coordinatePlane) 1 := Psub (vp j)
  have vi : Injective v := injOn_univ.mp hv
  have torusDis {u w : coordinatePlane} (hu : u ∈ ball 0 1)
      (hw : w ∈ ball 0 1) (ne : u ≠ w) :
      Disjoint (torusImage (fun t => χ (t,u))) (torusImage (fun t => χ (t,w))) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,_,rfl⟩ ⟨q,_,e⟩
    unfold centeredTorusChart at e
    exact ne (congrArg Prod.snd
      (χinj ⟨trivial,hu⟩ ⟨trivial,hw⟩ e.symm))
  refine ⟨v,vi,vp,fun j => square _ (vb j),
    fun j k n => torusDis (vb j) (vb k) (vi.ne n),?_⟩
  intro j i
  let F : Set coordinatePlane := v '' ({k : J | j ≠ k})
  have hF : F.Finite := (toFinite _).image _
  have hFsub : F ⊆ P := by rintro _ ⟨k,_,rfl⟩; exact vp _
  have h0F : (0 : coordinatePlane) ∉ F := fun h => Pzero (hFsub h)
  have hvF : v j ∉ F := by
    rintro ⟨k,hk,e⟩
    exact hk (vi e).symm
  have hpc : IsPathConnected (ball (0 : coordinatePlane) 1 \ F) :=
    hF.countable.countablyParametrized.isPathConnected_complement
      (t := 0) localDim_coordinatePlane (by decide) isOpen_ball
      ((convex_ball _ _).isConnected ⟨0,mem_ball_self zero_lt_one⟩)
  obtain ⟨p,hp⟩ := hpc.joinedIn (v j) ⟨vb j,hvF⟩ 0
    ⟨mem_ball_self zero_lt_one,h0F⟩
  let T := availableOpenSet (V \ W)
    (fun k => torusImage (fun t => χ (t,v k))) j
  have mh : TrivialBoundaryTransport T
      ((fun t => χ (t,0)) ∘ i.coordinateCircle) :=
    (mother i).mono (by
      intro x hx
      refine ⟨hx.1,?_⟩
      intro hm
      obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hm
      exact hx.2 (mem_iUnion₂.mpr ⟨v k,vp k,hk⟩))
  let H : ℝ × unitCircle → twoTorus × coordinatePlane :=
    fun x => (i.coordinateCircle x.2,p (Set.projIcc (0 : ℝ) 1 zero_le_one x.1))
  have hH : Continuous H := by
    unfold H
    have hcoord : Continuous i.coordinateCircle := by
      unfold TorusFactor.coordinateCircle
      cases i <;> simp only [TorusFactor.permute] <;> fun_prop
    have hpcont : Continuous (fun x : ℝ × unitCircle =>
        (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : unitInterval)) :=
      continuous_projIcc.comp continuous_fst
    exact (hcoord.comp continuous_snd).prodMk (p.continuous.comp hpcont)
  have hHmaps : MapsTo H (timeInterval ×ˢ (univ : Set unitCircle))
      (univ ×ˢ ball (0 : coordinatePlane) 1) :=
    fun x _ => ⟨trivial,(hp _).1⟩
  have hHavoid : MapsTo (χ ∘ H) (timeInterval ×ˢ (univ : Set unitCircle)) T := by
    intro x hx
    let w := p (Set.projIcc (0 : ℝ) 1 zero_le_one x.1)
    have hw := hp (Set.projIcc (0 : ℝ) 1 zero_le_one x.1)
    change χ (i.coordinateCircle x.2,w) ∈ T
    refine ⟨genClear w hw.1 i x.2,?_⟩
    intro h
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp h
    have hn : w ≠ v k := fun e => hw.2 ⟨k,hk,e.symm⟩
    exact disjoint_left.mp (torusDis hw.1 (vb k) hn)
      (PuncturedSquareData.coordinateCircle_mem_torusImage
        (c := fun t => χ (t,w)) i x.2) hk'
  have hHom : HomotopicOn
      ((fun t => χ (t,v j)) ∘ i.coordinateCircle)
      ((fun t => χ (t,0)) ∘ i.coordinateCircle) univ T := by
    refine HomotopicOn.intro (χ ∘ H) (χcont.comp hH.continuousOn hHmaps)
      hHavoid ?_ ?_
    · intro t _
      change χ (i.coordinateCircle t,p (Set.projIcc (0 : ℝ) 1 zero_le_one 0)) =
        χ (i.coordinateCircle t,v j)
      rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 by simp,p.source]
    · intro t _
      change χ (i.coordinateCircle t,p (Set.projIcc (0 : ℝ) 1 zero_le_one 1)) =
        χ (i.coordinateCircle t,0)
      rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 by simp,p.target]
  exact TrivialBoundaryTransport.of_homotopic hHom mh

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_parallelTori_with_relativeGenerators_P1C
