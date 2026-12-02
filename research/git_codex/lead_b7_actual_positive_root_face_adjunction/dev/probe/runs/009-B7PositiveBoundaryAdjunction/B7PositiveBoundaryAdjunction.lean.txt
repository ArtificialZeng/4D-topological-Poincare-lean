import B7SignedRimCylinder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
namespace Poincare4D.B7PositiveRoot

open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract (PositiveBoundary)
open BlockSpineConstruction (positive_eq_model positive_local_iff positive_outside_iff)

variable {n : ℕ}

abbrev OutsideRim (n : ℕ) := FiniteKinkPorts.Base n × sphere (0 : Plane) normalRadius
abbrev BoundaryCells (n : ℕ) := Σ _ : Fin n, TorusCylinder
abbrev BoundaryTrace (n : ℕ) := Σ _ : FiniteKinkPorts.Label n, RimPort

def outsideRimIn (p : OutsideRim n) : FiniteKinkPorts.Outside n :=
  (p.1, ⟨p.2.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp p.2.2).le⟩)

private theorem continuous_outsideRimIn :
    Continuous (outsideRimIn (n := n)) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem outsideRimIn_injective : Injective (outsideRimIn (n := n)) := by
  intro p q h
  exact Prod.ext (congrArg (fun y : FiniteKinkPorts.Outside n => y.1) h)
    (Subtype.ext (congrArg (fun y : FiniteKinkPorts.Outside n => y.2.val) h))

def traceIn (a : BoundaryTrace n) : FiniteKinkPorts.Trace n :=
  ⟨a.1, rimPortToTorus a.2⟩

def attachOutside (a : BoundaryTrace n) : OutsideRim n :=
  ((FiniteKinkPorts.outsidePort (traceIn a)).1, a.2.2)

theorem attachOutside_original (a : BoundaryTrace n) :
    outsideRimIn (attachOutside a) = FiniteKinkPorts.outsidePort (traceIn a) := rfl

def attachCell (s : Fin n → Bool) (a : BoundaryTrace n) : BoundaryCells n :=
  ⟨a.1.1, cylinderEnd (s a.1.1) a.1.2 a.2⟩

abbrev PositiveAdjunction (s : Fin n → Bool) :=
  AdjunctionSpace (attachCell s) (attachOutside (n := n))

def outsideToPositive (s : Fin n → Bool) (p : OutsideRim n) : PositiveBoundary s :=
  ⟨FiniteKinkPlumbing.outsideInclusion s (outsideRimIn p),
    (positive_outside_iff s _).mpr (mem_sphere_zero_iff_norm.mp p.2.2)⟩

def cellToPositive (s : Fin n → Bool) (p : BoundaryCells n) : PositiveBoundary s :=
  ⟨FiniteKinkPlumbing.localsInclusion s ⟨p.1, (signedLocalCylinder (s p.1) p.2).val⟩,
    (positive_local_iff s _).mpr (signedLocalCylinder (s p.1) p.2).2⟩

theorem continuous_outsideToPositive (s : Fin n → Bool) :
    Continuous (outsideToPositive s) :=
  ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
    continuous_outsideRimIn).subtype_mk _

theorem continuous_cellToPositive (s : Fin n → Bool) :
    Continuous (cellToPositive s) := by
  apply continuous_sigma
  intro k
  exact ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).continuous.comp
    (continuous_subtype_val.comp (signedLocalCylinder (s k)).continuous)).subtype_mk _

theorem outsideToPositive_injective (s : Fin n → Bool) :
    Injective (outsideToPositive s) := by
  intro p q h
  exact outsideRimIn_injective ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective
    (congrArg Subtype.val h))

theorem cellToPositive_injective (s : Fin n → Bool) :
    Injective (cellToPositive s) := by
  rintro ⟨j,p⟩ ⟨k,q⟩ h
  have he := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).injective (congrArg Subtype.val h)
  have hj : j = k := congrArg Sigma.fst he
  subst k
  exact congrArg (Sigma.mk j) ((signedLocalCylinder (s j)).injective
    (Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)))

theorem boundary_coherence (s : Fin n → Bool) (a : BoundaryTrace n) :
    cellToPositive s (attachCell s a) = outsideToPositive s (attachOutside a) := by
  apply Subtype.ext
  change FiniteKinkPlumbing.localInclusion s a.1.1
    (signedLocalCylinder (s a.1.1) (cylinderEnd (s a.1.1) a.1.2 a.2)).val =
      FiniteKinkPlumbing.outsideInclusion s (outsideRimIn (attachOutside a))
  rw [signedLocalCylinder_end, attachOutside_original]
  exact FiniteKinkPlumbing.port_coherence s (traceIn a)

/-- Equality of these original pieces is precisely equality along a full
labelled rim of one of the two original ports. -/
theorem cell_eq_outside_iff (s : Fin n → Bool) (c : BoundaryCells n) (p : OutsideRim n) :
    cellToPositive s c = outsideToPositive s p ↔
      ∃ a : BoundaryTrace n, attachCell s a = c ∧ attachOutside a = p := by
  constructor
  · intro h
    obtain ⟨a, ha, hp⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts s)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
      ⟨c.1, (signedLocalCylinder (s c.1) c.2).val⟩ (outsideRimIn p)).mp
        (congrArg Subtype.val h)
    have hn : ‖a.2.2.val‖ = normalRadius := by
      have he := congrArg (fun x : FiniteKinkPorts.Outside n => x.2.val) hp
      exact he ▸ mem_sphere_zero_iff_norm.mp p.2.2
    let ar : BoundaryTrace n := ⟨a.1, (a.2.1, ⟨a.2.2.val, mem_sphere_zero_iff_norm.mpr hn⟩)⟩
    have ht : traceIn ar = a := rfl
    have hout : attachOutside ar = p :=
      outsideRimIn_injective ((attachOutside_original ar).trans (ht ▸ hp))
    refine ⟨ar, cellToPositive_injective s ?_, hout⟩
    rw [boundary_coherence, hout, h]
  · rintro ⟨a, rfl, rfl⟩
    exact boundary_coherence s a

private def boundarySum (s : Fin n → Bool) :
    BoundaryCells n ⊕ OutsideRim n → PositiveBoundary s :=
  Sum.elim (cellToPositive s) (outsideToPositive s)

private theorem continuous_boundarySum (s : Fin n → Bool) : Continuous (boundarySum s) :=
  continuous_sum_dom.mpr ⟨continuous_cellToPositive s, continuous_outsideToPositive s⟩

private theorem boundarySum_rel (s : Fin n → Bool) (u v : BoundaryCells n ⊕ OutsideRim n)
    (h : adjunctionRel (attachCell s) (attachOutside (n := n)) u v) :
    boundarySum s u = boundarySum s v := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact boundary_coherence s a
  · exact (boundary_coherence s a).symm

def positiveBoundaryRead (s : Fin n → Bool) : PositiveAdjunction s → PositiveBoundary s :=
  Quot.lift (boundarySum s) (boundarySum_rel s)

private theorem continuous_positiveBoundaryRead (s : Fin n → Bool) :
    Continuous (positiveBoundaryRead s) :=
  continuous_adjunction_lift _ _ (boundarySum_rel s) (continuous_boundarySum s)

private theorem injective_positiveBoundaryRead (s : Fin n → Bool) :
    Injective (positiveBoundaryRead s) := by
  intro x y
  revert y
  refine Quot.induction_on x ?_
  intro u y
  refine Quot.induction_on y ?_
  intro v
  cases u with
  | inl c =>
    cases v with
    | inl d =>
      intro h
      have hc : c = d := cellToPositive_injective s h
      subst d
      rfl
    | inr p =>
      intro h
      obtain ⟨a, rfl, rfl⟩ := (cell_eq_outside_iff s c p).mp h
      exact adjunction_coherence _ _ a
  | inr p =>
    cases v with
    | inl c =>
      intro h
      obtain ⟨a, rfl, rfl⟩ := (cell_eq_outside_iff s c p).mp h.symm
      exact (adjunction_coherence _ _ a).symm
    | inr q =>
      intro h
      have hp : p = q := outsideToPositive_injective s h
      subst q
      rfl

private theorem surjective_positiveBoundaryRead (s : Fin n → Bool) :
    Surjective (positiveBoundaryRead s) := by
  rintro ⟨x,hx⟩
  change x ∈ PlacementContract.positiveFace s at hx
  rw [positive_eq_model] at hx
  rcases hx with ⟨⟨k,q⟩,hq,rfl⟩ | ⟨p,hp,rfl⟩
  · let c : SignedBoundary (s k) := ⟨q,hq⟩
    refine ⟨adjunctionCell (attachCell s) attachOutside ⟨k,(signedLocalCylinder (s k)).symm c⟩,?_⟩
    apply Subtype.ext
    change FiniteKinkPlumbing.localInclusion s k
      (signedLocalCylinder (s k) ((signedLocalCylinder (s k)).symm c)).val = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · let p' : OutsideRim n := (p.1, ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hp⟩)
    exact ⟨adjunctionLower (i := attachCell s) attachOutside p', rfl⟩

instance positiveAdjunctionCompact (s : Fin n → Bool) : CompactSpace (PositiveAdjunction s) :=
  (isQuotientMap_adjunctionMk (attachCell s) attachOutside).surjective.compactSpace
    (continuous_adjunctionMk _ _)

def positiveBoundaryAdjunction (s : Fin n → Bool) : PositiveAdjunction s ≃ₜ PositiveBoundary s :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (positiveBoundaryRead s)
      ⟨injective_positiveBoundaryRead s, surjective_positiveBoundaryRead s⟩)
    (continuous_positiveBoundaryRead s)

theorem positiveBoundaryAdjunction_outside (s : Fin n → Bool) (p : OutsideRim n) :
    positiveBoundaryAdjunction s (adjunctionLower (i := attachCell s) attachOutside p) =
      outsideToPositive s p := rfl

theorem positiveBoundaryAdjunction_cell (s : Fin n → Bool) (k : Fin n) (x : TorusCylinder) :
    positiveBoundaryAdjunction s (adjunctionCell (attachCell s) attachOutside ⟨k,x⟩) =
      cellToPositive s ⟨k,x⟩ := rfl

theorem positiveBoundaryAdjunction_end (s : Fin n → Bool) (k : Fin n) (e : Bool) (p : RimPort) :
    (positiveBoundaryAdjunction s
      (adjunctionCell (attachCell s) attachOutside ⟨k,cylinderEnd (s k) e p⟩)).val =
      FiniteKinkPlumbing.outsideInclusion s
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus p⟩) := by
  exact congrArg Subtype.val (boundary_coherence s (⟨(k,e),p⟩ : BoundaryTrace n))

def positiveBoundaryZero (s : Fin 0 → Bool) : OutsideRim 0 ≃ₜ PositiveBoundary s :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (outsideToPositive s) ⟨outsideToPositive_injective s, by
      rintro ⟨x,hx⟩
      change x ∈ PlacementContract.positiveFace s at hx
      rw [positive_eq_model] at hx
      rcases hx with ⟨⟨k,q⟩,_,_⟩ | ⟨p,hp,rfl⟩
      · exact Fin.elim0 k
      · exact ⟨(p.1, ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hp⟩), rfl⟩⟩)
    (continuous_outsideToPositive s)

theorem positiveBoundaryZero_apply (s : Fin 0 → Bool) (p : OutsideRim 0) :
    (positiveBoundaryZero s p).val = FiniteKinkPlumbing.outsideInclusion s (outsideRimIn p) := rfl

end Poincare4D.B7PositiveRoot
