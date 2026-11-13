import CylinderPieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract
variable {n : ℕ}

 def traceScale (t : I) (a : FiniteKinkPorts.Trace n) : FiniteKinkPorts.Trace n :=
  ⟨a.1,(a.2.1,scaleNormal t a.2.2)⟩

 theorem outsideRun_port (t : I) (a : FiniteKinkPorts.Trace n) :
    outsideRun t (FiniteKinkPorts.outsidePort a) = FiniteKinkPorts.outsidePort (traceScale t a) := rfl

 theorem localRun_port (s : Fin n → Bool) (t : I) (a : FiniteKinkPorts.Trace n) :
    localRun s t (FiniteKinkPlumbing.localPorts s a) = FiniteKinkPlumbing.localPorts s (traceScale t a) := by
  have h := FiniteKinkRetraction.localsHomotopy_port s (unitInterval.symm t) a
  change localRun s t (FiniteKinkPlumbing.localPorts s a) =
    FiniteKinkPlumbing.localPorts s (FiniteKinkRetraction.traceContraction (unitInterval.symm t) a) at h
  rw [h]
  apply congrArg (FiniteKinkPlumbing.localPorts s)
  apply congrArg (Sigma.mk a.1)
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1-(unitInterval.symm t : ℝ)) • (a.2.2 : Plane) = (t : ℝ) • (a.2.2 : Plane)
  rw [unitInterval.coe_symm_eq]
  congr 1
  ring

 theorem localRun_injective (s : Fin n → Bool) (t : I) (ht : 0 < (t : ℝ))
    (p q : FiniteKinkPlumbing.LocalPatches s) (hp : p ∈ FiniteKinkBoundary.localBoundary s)
    (hq : q ∈ FiniteKinkBoundary.localBoundary s) (he : localRun s t p = localRun s t q) : p = q := by
  rcases p with ⟨k,p⟩
  rcases q with ⟨j,q⟩
  have hkj : k = j := congrArg Sigma.fst he
  subst j
  apply congrArg (Sigma.mk k)
  exact actual_local_injective (s k) p q t ht hp hq (eq_of_heq (Sigma.mk.inj he).2)

 theorem outsideRun_injective (t : I) (ht : 0 < (t : ℝ)) :
    Function.Injective (outsideRun (n := n) t) := by
  intro p q he
  have hf := congrArg (fun v : FiniteKinkPorts.Outside n => v.1) he
  change p.1 = q.1 at hf
  refine Prod.ext hf (Subtype.ext ?_)
  have hn := congrArg (fun p : FiniteKinkPorts.Outside n => (p.2 : Plane)) he
  exact smul_right_injective (M := Plane) ht.ne' hn

 theorem run_mixed (s : Fin n → Bool) (t : I) (ht : 0 < (t : ℝ))
    (p : FiniteKinkPlumbing.LocalPatches s) (q : FiniteKinkPorts.Outside n)
    (hp : p ∈ FiniteKinkBoundary.localBoundary s) (hq : ‖(q.2 : Plane)‖ = normalRadius)
    (he : FiniteKinkPlumbing.localsInclusion s (localRun s t p) =
      FiniteKinkPlumbing.outsideInclusion s (outsideRun t q)) :
    FiniteKinkPlumbing.localsInclusion s p = FiniteKinkPlumbing.outsideInclusion s q := by
  obtain ⟨a,ha,hb⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts s)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) (localRun s t p) (outsideRun t q)).mp he
  let a0 : FiniteKinkPorts.Trace n := ⟨a.1,(a.2.1,q.2)⟩
  have hbase : FiniteKinkPorts.outsidePort a0 = q := by
    have hf := congrArg (fun v : FiniteKinkPorts.Outside n => v.1) hb
    change (FiniteKinkPorts.outsidePort a0).1 = q.1 at hf
    exact Prod.ext hf rfl
  have htrace : traceScale t a0 = a := by
    apply FiniteKinkPorts.injective_outsidePort n
    rw [← outsideRun_port,hbase,hb]
  have hpa : p = FiniteKinkPlumbing.localPorts s a0 := by
    apply localRun_injective s t ht p _ hp
    · apply (FiniteKinkBoundary.localPorts_mem_boundary_iff s a0).mpr
      exact hq
    · rw [localRun_port,htrace]
      exact ha.symm
  rw [hpa]
  exact (FiniteKinkPlumbing.port_coherence s a0).trans
    (congrArg (FiniteKinkPlumbing.outsideInclusion s) hbase)

 theorem run_injective_positive (s : Fin n → Bool) (t : I) (ht : 0 < (t : ℝ))
    (x y : Block s) (hx : x ∈ positiveFace s) (hy : y ∈ positiveFace s)
    (he : FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,x) =
      FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,y)) : x = y := by
  rw [positive_eq_model] at hx hy
  rcases hx with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;>
    rcases hy with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
  · rw [homotopy_localRun,homotopy_localRun] at he
    exact congrArg (FiniteKinkPlumbing.localsInclusion s) (localRun_injective s t ht p q hp hq
      ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).injective he))
  · rw [homotopy_localRun,homotopy_outsideRun] at he
    exact run_mixed s t ht p q hp hq he
  · rw [homotopy_outsideRun,homotopy_localRun] at he
    exact (run_mixed s t ht q p hq hp he.symm).symm
  · rw [homotopy_outsideRun,homotopy_outsideRun] at he
    exact congrArg (FiniteKinkPlumbing.outsideInclusion s) (outsideRun_injective t ht
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective he))

 theorem candidate_product_equal (s : Fin n → Bool) (a b : PositiveBoundary s) (t u : I)
    (h : cylinderProductCandidate s (a,t) = cylinderProductCandidate s (b,u)) :
    mappingCylinderProduct (collapseCandidate s) (a,t) = mappingCylinderProduct (collapseCandidate s) (b,u) := by
  have hh := congrArg (height s) h
  rw [height_product,height_product] at hh
  have htu : t = u := Subtype.ext hh
  subst u
  by_cases ht : t = 0
  · subst t
    rw [mappingCylinder_seam,mappingCylinder_seam]
    apply congrArg (mappingCylinderOriginal (collapseCandidate s))
    exact Subtype.ext ((cylinderProductCandidate_seam s a).symm.trans (h.trans (cylinderProductCandidate_seam s b)))
  · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => ht (Subtype.ext he.symm))
    have hab : a = b := Subtype.ext (run_injective_positive s t ht' a.val b.val a.property b.property h)
    rw [hab]

 theorem candidate_product_core (s : Fin n → Bool) (a : PositiveBoundary s) (t : I) (c : ActualCore s)
    (h : cylinderProductCandidate s (a,t) = c.val) :
    mappingCylinderProduct (collapseCandidate s) (a,t) = mappingCylinderOriginal (collapseCandidate s) c := by
  have hh := congrArg (height s) h
  rw [height_product,height_core] at hh
  have ht : t = 0 := Subtype.ext hh
  subst t
  rw [mappingCylinder_seam]
  apply congrArg (mappingCylinderOriginal (collapseCandidate s))
  exact Subtype.ext ((cylinderProductCandidate_seam s a).symm.trans h)

 theorem cylinderMapCandidate_injective (s : Fin n → Bool) : Function.Injective (cylinderMapCandidate s) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  cases x with
  | inl p =>
    cases y with
    | inl q => exact candidate_product_equal s p.1 q.1 p.2 q.2 h
    | inr c => exact candidate_product_core s p.1 p.2 c h
  | inr c =>
    cases y with
    | inl p => exact (candidate_product_core s p.1 p.2 c h.symm).symm
    | inr d => exact congrArg (mappingCylinderOriginal (collapseCandidate s)) (Subtype.ext h)

end Poincare4D.BlockSpineConstruction
