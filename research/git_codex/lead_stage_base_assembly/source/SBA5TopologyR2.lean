import SBA5ChildChartsR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : Halves s)

theorem glued_child_nonneg {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (hi : 0 ≤ q.1.im) (hz : ‖q.2‖ ≤ s.delta) :
    glued s H q = blockIn T m (s.d+1) s.hd s.w (H.C.G q) := by
  by_cases h0 : q.1.im = 0
  · obtain ⟨a,ha,han,hG⟩ := glued_seam s H hq h0 hz
    have hc : q ∈ SBase.childClosed s.delta H.C.ε := ⟨hi,by rw [h0]; exact H.C.ε_pos,hz⟩
    obtain ⟨b,hb,hbn,hC⟩ := H.C.trace q hc h0
    have hab : a = b := Prod.ext (ha.trans hb.symm) (Subtype.ext (han.trans hbn.symm))
    subst b
    rw [hC]
    exact hG
  · simp [glued,not_le_of_gt (lt_of_le_of_ne hi (Ne.symm h0))]

theorem glued_window_injective (τ : ℝ) : Function.Injective
    (fun q : (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient) => glued s H q) := by
  intro q q' he
  obtain ⟨hz,him,n,hn⟩ := glued_inj s H q.property.1 q'.property.1 he
  have hb := abs_lt.mp (show |q.val.1.re-τ| < (1/4 : ℝ) from q.property.2)
  have hb' := abs_lt.mp (show |q'.val.1.re-τ| < (1/4 : ℝ) from q'.property.2)
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith
  have hhi : (n : ℝ) < 1 := by linarith
  have hno : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hni : n < (1 : ℤ) := by exact_mod_cast hhi
  have hn0 : n = 0 := by omega
  have hre : q'.val.1.re = q.val.1.re := by simpa [hn0] using hn
  exact Subtype.ext (Prod.ext (Complex.ext hre.symm him.symm) hz.symm)

theorem glued_window_continuous (τ : ℝ) : Continuous
    (fun q : (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient) => glued s H q) := by
  let D := (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient)
  let f : D → Stage T m := fun q => glued s H q
  let A : Set D := {q | 0 ≤ q.val.1.im ∧ ‖q.val.2‖ ≤ s.delta}
  let B : Set D := {q | q.val.1.im ≤ 0}
  have him : Continuous (fun q : D => q.val.1.im) := by fun_prop
  have hnorm : Continuous (fun q : D => ‖q.val.2‖) := by fun_prop
  have hA : IsClosed A := (isClosed_le continuous_const him).inter (isClosed_le hnorm continuous_const)
  have hB : IsClosed B := isClosed_le him continuous_const
  have hchild : ∀ q : A, q.val.val ∈ SBase.childClosed s.delta H.C.ε := by
    intro q
    exact ⟨q.property.1,lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self _) q.val.property.1.1)
      H.width_le,q.property.2⟩
  have hc : Continuous (childCoord s.count s.twist s.delta) :=
    (ThreeStageSmoothAtlas.contDiff_childCoord s.count s.twist s.delta).continuous
  have h1 : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hf : A.domRestrict f = fun q : A => blockIn T m (s.d+1) s.hd s.w
        (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d+1) s.w)
          (SBase.childOutside s.twist (δ := s.delta) (ExplicitFiniteGeneratorTubes.radius_pos _ _) H.C.ε_small q.val.val (hchild q))) := by
      funext q
      change glued s H q.val.val = _
      rw [show glued s H q.val.val = blockIn T m (s.d+1) s.hd s.w (H.C.G q.val.val) from
        glued_child_nonneg s H q.val.property.1 q.property.1 q.property.2]
      apply congrArg (blockIn T m (s.d+1) s.hd s.w)
      apply outsideRep_unique (T.sign (s.d+1) s.w) (H.C.coordinates.1 _ (hchild q))
      exact ⟨_,rfl,rfl⟩
    rw [hf]
    refine (blockIn T m (s.d+1) s.hd s.w).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have h2 : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : B → (ParentCollarLead.parentSide s.delta H.P.ε ∩ phaseWindow τ : Set Ambient) :=
      fun q => ⟨q.val.val,⟨⟨q.val.property.1,q.property⟩,q.val.property.2⟩⟩
    have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hf : B.domRestrict f = fun q : B => blockIn T m s.d (le_of_lt s.hd) s.parent (H.P.G (j q)) := by
      funext q
      exact glued_parent_eq s H q.property
    rw [hf]
    exact (blockIn T m s.d (le_of_lt s.hd) s.parent).continuous.comp ((H.P.emb τ).continuous.comp hj)
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro q
    rcases q.property.1.2.2 with hi | hz
    · exact Or.inr hi
    · rcases le_total 0 q.val.1.im with hi | hi
      · exact Or.inl ⟨hi,hz⟩
      · exact Or.inr hi
  change Continuous f
  rw [← continuousOn_univ,← hcover]
  exact h1.union_of_isClosed h2 hA hB

/-- The remaining topological obligation is only openness; continuity and
phase-window injectivity have been proved. -/
def CollarOpenness : Prop := ∀ τ : ℝ, IsOpenMap
  (fun q : (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient) => glued s H q)

theorem collarEmbedding_of_open (O : CollarOpenness s H) : CollarEmbedding s H := fun τ =>
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (glued_window_continuous s H τ) (glued_window_injective s H τ) (O τ)
end Poincare4D.SBA5.R2
