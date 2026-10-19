import Poincare4D.ParentCocore

/-! The genuine cut-open quotient: the outside disk bundle is split along
the imaginary co-core before the two local ports are attached. All spaces,
port maps, and the folding map to the original parent are constructed.
No four-ball, unknot, framing or Kirby comparison is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentKirbyBridge
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing

def sideCondition (b : Bool) (z : Plane) : Prop := if b then z.re ≤ 0 else 0 ≤ z.re

def halfOutside (b : Bool) : Set Outside := {p | sideCondition b (p.1 : Plane)}

theorem isClosed_halfOutside (b : Bool) : IsClosed (halfOutside b) := by
  cases b
  · exact isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst))
  · exact isClosed_le (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst)) continuous_const

instance instCompactHalfOutside (b : Bool) : CompactSpace (halfOutside b) :=
  isCompact_iff_compactSpace.mp (isClosed_halfOutside b).isCompact

abbrev CutOutside := Σ b : Bool, halfOutside b

def forgetHalf : C(CutOutside,Outside) where
  toFun p := p.2.val
  continuous_toFun := continuous_sigma fun _ => continuous_subtype_val

theorem surjective_forgetHalf : Function.Surjective forgetHalf := by
  intro p
  by_cases h : 0 ≤ (p.1 : Plane).re
  · exact ⟨⟨false,⟨p,h⟩⟩,rfl⟩
  · exact ⟨⟨true,⟨p,(lt_of_not_ge h).le⟩⟩,rfl⟩

theorem outsidePorts_side (a : Ports) : outsidePorts a ∈ halfOutside a.1 := by
  have hz := Complex.abs_re_le_norm (a.2.1 : Plane)
  rw [mem_sphere_zero_iff_norm.mp a.2.1.property] at hz
  rcases a with ⟨b,z,w⟩
  cases b
  · change 0 ≤ (GlobalSelfPlumbing.center false + (z:Plane)).re
    norm_num [GlobalSelfPlumbing.center,abs_le,portRadius] at hz ⊢
    linarith [hz.1]
  · change (GlobalSelfPlumbing.center true + (z:Plane)).re ≤ 0
    norm_num [GlobalSelfPlumbing.center,abs_le,portRadius] at hz ⊢
    linarith [hz.2]

def cutOutsidePorts : Ports → CutOutside := fun a => ⟨a.1,⟨outsidePorts a,outsidePorts_side a⟩⟩

theorem forgetHalf_cutOutsidePorts (a : Ports) : forgetHalf (cutOutsidePorts a) = outsidePorts a := rfl

theorem continuous_cutOutsidePorts : Continuous cutOutsidePorts := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  have hc : Continuous (fun p : Torus =>
      (⟨outsidePorts (b,p),outsidePorts_side (b,p)⟩ : halfOutside b)) := by
    apply Continuous.subtype_mk
    exact continuous_outsidePort b
  exact continuous_sigmaMk.comp hc

theorem injective_cutOutsidePorts : Function.Injective cutOutsidePorts := by
  intro a b h
  exact injective_outsidePorts (congrArg forgetHalf h)

theorem isClosedEmbedding_cutOutsidePorts : IsClosedEmbedding cutOutsidePorts :=
  continuous_cutOutsidePorts.isClosedEmbedding injective_cutOutsidePorts

abbrev CutSpace (negative : Bool) := AdjunctionSpace (localPorts negative) cutOutsidePorts

instance instT2CutSpace (negative : Bool) : T2Space (CutSpace negative) :=
  Manifold.Attachment.adjunction_t2Space (localPorts negative) cutOutsidePorts
    (injective_localPorts negative) injective_cutOutsidePorts
    (continuous_localPorts negative) continuous_cutOutsidePorts

instance instCompactCutSpace (negative : Bool) : CompactSpace (CutSpace negative) :=
  (isQuotientMap_adjunctionMk (localPorts negative) cutOutsidePorts).surjective.compactSpace
    (continuous_adjunctionMk (localPorts negative) cutOutsidePorts)

def cutLocal (negative : Bool) : C(LocalPatch negative,CutSpace negative) :=
  ⟨adjunctionCell (localPorts negative) cutOutsidePorts,continuous_adjunctionCell _ _⟩

def cutLower (negative : Bool) : C(CutOutside,CutSpace negative) :=
  ⟨adjunctionLower (i:=localPorts negative) cutOutsidePorts,continuous_adjunctionLower _ _⟩

theorem isClosedEmbedding_cutLocal (negative : Bool) : IsClosedEmbedding (cutLocal negative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (localPorts negative) cutOutsidePorts
    (injective_localPorts negative) injective_cutOutsidePorts
    (continuous_localPorts negative) continuous_cutOutsidePorts

theorem isClosedEmbedding_cutLower (negative : Bool) : IsClosedEmbedding (cutLower negative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (localPorts negative) cutOutsidePorts
    (injective_localPorts negative) injective_cutOutsidePorts
    (continuous_localPorts negative) continuous_cutOutsidePorts

private def foldRepresentative (negative : Bool) : LocalPatch negative ⊕ CutOutside → Space negative :=
  Sum.elim (localInclusion negative) (outsideInclusion negative ∘ forgetHalf)

private theorem foldRepresentative_rel (negative : Bool) (x y : LocalPatch negative ⊕ CutOutside)
    (h : adjunctionRel (localPorts negative) cutOutsidePorts x y) :
    foldRepresentative negative x = foldRepresentative negative y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact innerPort_coherence negative a
  · exact (innerPort_coherence negative a).symm

def fold (negative : Bool) : C(CutSpace negative,Space negative) :=
  ⟨Quot.lift (foldRepresentative negative) (foldRepresentative_rel negative),
    continuous_adjunction_lift (localPorts negative) cutOutsidePorts (foldRepresentative_rel negative)
      (Continuous.sumElim (isClosedEmbedding_localInclusion negative).continuous
        ((isClosedEmbedding_outsideInclusion negative).continuous.comp forgetHalf.continuous))⟩

theorem fold_local (negative : Bool) (p : LocalPatch negative) :
    fold negative (cutLocal negative p) = localInclusion negative p := rfl

theorem fold_lower (negative : Bool) (p : CutOutside) :
    fold negative (cutLower negative p) = outsideInclusion negative (forgetHalf p) := rfl

theorem surjective_fold (negative : Bool) : Function.Surjective (fold negative) := by
  intro p
  obtain ⟨q,rfl⟩ := (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).surjective p
  cases q with
  | inl q => exact ⟨cutLocal negative q,rfl⟩
  | inr q =>
    obtain ⟨r,hr⟩ := surjective_forgetHalf q
    exact ⟨cutLower negative r,congrArg (outsideInclusion negative) hr⟩

theorem isQuotientMap_fold (negative : Bool) : IsQuotientMap (fold negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_fold negative) (fold negative).continuous

def cocoreHalf (b : Bool) : C(Cocore,CutOutside) where
  toFun p := ⟨b,⟨cocoreOutside p,by cases b <;> simp [halfOutside,sideCondition,cocoreOutside,imaginaryPoint_re]⟩⟩
  continuous_toFun := continuous_sigmaMk.comp (cocoreOutside.continuous.subtype_mk _)

def cutCocore (negative b : Bool) : C(Cocore,CutSpace negative) :=
  (cutLower negative).comp (cocoreHalf b)

theorem isClosedEmbedding_cutCocore (negative b : Bool) : IsClosedEmbedding (cutCocore negative b) := by
  apply (cutCocore negative b).continuous.isClosedEmbedding
  intro p q h
  have hh := (isClosedEmbedding_cutLower negative).injective h
  exact injective_cocoreOutside (congrArg forgetHalf hh)

theorem disjoint_cutCocore (negative : Bool) :
    Disjoint (range (cutCocore negative false)) (range (cutCocore negative true)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,h⟩
  have hh := congrArg Sigma.fst ((isClosedEmbedding_cutLower negative).injective h)
  exact Bool.noConfusion hh

theorem fold_cutCocore (negative b : Bool) (p : Cocore) :
    fold negative (cutCocore negative b p) = cocore negative p := rfl

/-- The complete preimage of the original cut is exactly the two actual
closed disjoint co-core copies in the cut-open quotient. -/
theorem preimage_fold_cutSet (negative : Bool) :
    fold negative ⁻¹' cutSet negative =
      range (cutCocore negative false) ∪ range (cutCocore negative true) := by
  ext p
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      constructor
      · exact fun h => (localInclusion_not_mem_cutSet negative p h).elim
      · rintro (⟨q,hq⟩|⟨q,hq⟩)
        all_goals
          have hh := congrArg (fold negative) hq
          change cocore negative q = localInclusion negative p at hh
          exact (localInclusion_not_mem_cutSet negative p ⟨q,hh⟩).elim
    | inr p =>
      constructor
      · intro h
        have hp := (outsideInclusion_mem_cutSet_iff negative (forgetHalf p)).mp h
        obtain ⟨q,hq⟩ := (show forgetHalf p ∈ range cocoreOutside by rw [range_cocoreOutside]; exact hp)
        have he : p = cocoreHalf p.1 q := by
          rcases p with ⟨b,p⟩
          apply congrArg (Sigma.mk b)
          exact Subtype.ext hq.symm
        rw [he]
        cases p.1
        · exact Or.inl ⟨q,rfl⟩
        · exact Or.inr ⟨q,rfl⟩
      · rintro (⟨q,hq⟩|⟨q,hq⟩)
        all_goals exact ⟨q,congrArg (fold negative) hq⟩

theorem sideCondition_unique {z : Plane} {b c : Bool}
    (hb : sideCondition b z) (hc : sideCondition c z) (hz : z.re ≠ 0) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (hz (le_antisymm hc hb)).elim
  · exact (hz (le_antisymm hb hc)).elim
  · rfl

theorem forgetHalf_inj_of_re_ne_zero {p q : CutOutside}
    (h : forgetHalf p = forgetHalf q) (hz : ((forgetHalf p).1 : Plane).re ≠ 0) : p = q := by
  have hbc : p.1 = q.1 := sideCondition_unique p.2.property
    (by change sideCondition q.1 ((forgetHalf p).1 : Plane)
        rw [h]
        exact q.2.property) hz
  rcases p with ⟨b,p⟩
  rcases q with ⟨c,q⟩
  change b = c at hbc
  subst c
  exact congrArg (Sigma.mk b) (Subtype.ext h)

theorem cutOutside_eq_port_of_forget (p : CutOutside) (a : Ports)
    (h : forgetHalf p = outsidePorts a) : p = cutOutsidePorts a :=
  forgetHalf_inj_of_re_ne_zero h (by rw [h]; exact outsidePort_re_ne_zero a)

theorem fold_local_eq_lower_imp (negative : Bool) (p : LocalPatch negative) (q : CutOutside)
    (h : fold negative (cutLocal negative p) = fold negative (cutLower negative q)) :
    cutLocal negative p = cutLower negative q := by
  obtain ⟨a,ha,hq⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
    injective_outsidePorts p (forgetHalf q)).mp h
  rw [← ha,cutOutside_eq_port_of_forget q a hq.symm]
  exact adjunction_coherence (localPorts negative) cutOutsidePorts a

theorem cutOutside_eq_cocoreHalf (p : CutOutside) (q : Cocore)
    (h : forgetHalf p = cocoreOutside q) : p = cocoreHalf p.1 q := by
  rcases p with ⟨b,p⟩
  exact congrArg (Sigma.mk b) (Subtype.ext h)

/-- Complete actual folding fibers: the only identifications are the two
co-core copies, with their entire three-dimensional parameter unchanged. -/
theorem fold_eq_iff (negative : Bool) (x y : CutSpace negative) :
    fold negative x = fold negative y ↔ x = y ∨ ∃ p : Cocore,
      (x = cutCocore negative false p ∧ y = cutCocore negative true p) ∨
      (x = cutCocore negative true p ∧ y = cutCocore negative false p) := by
  constructor
  · intro h
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        cases x with
        | inl p =>
          cases y with
          | inl q =>
            exact Or.inl (congrArg (cutLocal negative)
              ((isClosedEmbedding_localInclusion negative).injective h))
          | inr q => exact Or.inl (fold_local_eq_lower_imp negative p q h)
        | inr p =>
          cases y with
          | inl q => exact Or.inl (fold_local_eq_lower_imp negative q p h.symm).symm
          | inr q =>
            have hpq : forgetHalf p = forgetHalf q :=
              (isClosedEmbedding_outsideInclusion negative).injective h
            by_cases hz : ((forgetHalf p).1 : Plane).re = 0
            · obtain ⟨z,hz'⟩ := (show forgetHalf p ∈ range cocoreOutside by
                rw [range_cocoreOutside]; exact hz)
              have hp := cutOutside_eq_cocoreHalf p z hz'.symm
              have hq := cutOutside_eq_cocoreHalf q z (hpq.symm.trans hz'.symm)
              change cutLower negative p = cutLower negative q ∨ _
              rw [hp,hq]
              cases p.1 <;> cases q.1
              · exact Or.inl rfl
              · exact Or.inr ⟨z,Or.inl ⟨rfl,rfl⟩⟩
              · exact Or.inr ⟨z,Or.inr ⟨rfl,rfl⟩⟩
              · exact Or.inl rfl
            · exact Or.inl (congrArg (cutLower negative) (forgetHalf_inj_of_re_ne_zero hpq hz))
  · rintro (rfl | ⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · rfl
    · rw [fold_cutCocore,fold_cutCocore]
    · rw [fold_cutCocore,fold_cutCocore]

end Poincare4D.ActualParentKirbyBridge
