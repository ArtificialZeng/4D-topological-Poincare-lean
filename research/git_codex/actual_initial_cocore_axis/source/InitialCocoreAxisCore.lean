import CocoreAxisCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInitialCocoreAxis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open ActualNativeInteriorPair ActualBoundedEndPair EndRoundingSameCut
open ControlledDeepPairScale ActualCompactCollarScaleContract
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem index_fst_zero (k : ℕ) (h : k=2) (b : ClosedCell 3) :
    ((handleIndexHomeomorph k h ((⟨0,by simp⟩:ClosedCell 2),b)).1 :
      EuclideanSpace ℝ (Fin k))=0 := by
  subst k
  rfl

private theorem index_snd_norm (k : ℕ) (h : k=2) (b : ClosedCell 3) :
    ‖((handleIndexHomeomorph k h ((⟨0,by simp⟩:ClosedCell 2),b)).2 :
      EuclideanSpace ℝ (Fin (5-k)))‖=‖b.val‖ := by
  subst k
  rfl

section Coordinate
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- Exact physical face restriction of the actual bounded cut-axis map. -/
theorem controlled_axis_coordinate (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : StandardHandle (F.interior.k p.val) (5-F.interior.k p.val))
    (hx : (x.1:EuclideanSpace ℝ (Fin (F.interior.k p.val)))=0) :
    (interiorTargetCoordinate A p
      (controlledInteriorFaceHomeomorph A p (interiorCellPhysical A p x))).val=
      recombine (F.interior.hk p.val) 0
        ((A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))) := by
  have h := actual_cut_axis c (interiorCut A p) (interiorCut_radius_pos A p)
    (A.qI p) ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) x hx
  exact congrArg Prod.fst h
end Coordinate

/-- The entire actual closed cocore disk is the same-vector axis of the SAME
original chart before suspension. No local angular/radius conclusion is input. -/
theorem initialCocoreAxisTarget_holds : initialCocoreAxisTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg p h₂ b
  let x := selectedCellParameters F p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)
  let y := recombine (F.interior.hk p.val) 0
    ((A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))
  let w := (controlledAllStrataPastingHomeomorph A
    (A.cut.unionHomeomorph hg (selectedPoint A.cut p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)))).val
  let z := interiorCellPhysical A p x
  let t := interiorTargetCoordinate A p (controlledInteriorFaceHomeomorph A p z)
  have hxn : (x.1:EuclideanSpace ℝ (Fin (F.interior.k p.val)))=0 :=
    index_fst_zero (F.interior.k p.val) h₂ b
  have hxs : ‖(x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖=‖b.val‖ :=
    index_snd_norm (F.interior.k p.val) h₂ b
  have hcoordinate : t.val=y := controlled_axis_coordinate A p x hxn
  let wsrc : allAttachmentSource A :=
    ⟨nativeInteriorSourceMap A p z,
      Or.inr ⟨⟨.inl p,x⟩,(nativeInteriorSource_original_cell A p x).symm⟩⟩
  have hsource : A.cut.unionHomeomorph hg
      (selectedPoint A.cut p h₂ ((⟨0,by simp⟩:ClosedCell 2),b))=wsrc := by
    apply Subtype.ext
    exact (nativeInteriorSource_original_cell A p x).symm
  have hregion : wsrc.val∈allRegion A (.inl p) :=
    whole_original_interior_cell_subset_nativeRegion A p
      ⟨x,(nativeInteriorSource_original_cell A p x).symm⟩
  have hmap : (controlledAllStrataPastingHomeomorph A wsrc).val=
      nativeInteriorTargetMap A p (controlledInteriorFaceHomeomorph A p z) := by
    rw [controlledAllStrataPastingHomeomorph_on_region A (.inl p) wsrc hregion]
    change (controlledInteriorLiteralPairHomeomorph A p
      ⟨nativeInteriorSourceMap A p z,_⟩).val=_
    exact controlledInteriorLiteralPair_apply A p z
  have hw : w=(F.interior.D p.val).χ y := by
    change (controlledAllStrataPastingHomeomorph A
      (A.cut.unionHomeomorph hg (selectedPoint A.cut p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)))).val=_
    rw [hsource,hmap]
    change (A.DI p).χ t.val=_
    rw [hcoordinate,(A.sameI p).1]
  have hy : y∈(F.interior.D p.val).χ.source := by
    rw [←(A.sameI p).1,←hcoordinate]
    exact interiorBall_source A p t
  have hi : (F.interior.D p.val).χ.symm w=y := by
    rw [hw]
    exact (F.interior.D p.val).χ.left_inv hy
  have hn : negPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=0 := by
    rw [hi]
    exact negPart_recombine (F.interior.hk p.val) _ _
  have hp : posPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=
      (A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) := by
    rw [hi]
    exact posPart_recombine (F.interior.hk p.val) _ _
  have hnorm : morseNorm 5 y=(A.qI p).r*‖b.val‖ := by
    have hs : morseNorm 5 y^2=((A.qI p).r*‖b.val‖)^2 := by
      change morseNorm 5 (recombine (F.interior.hk p.val) 0
        ((A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))^2=_
      rw [morseNorm_recombine_sq]
      simp only [norm_zero,zero_pow (by decide : 2≠0),zero_add,norm_smul,
        Real.norm_eq_abs,abs_of_pos (A.qI p).r_pos,hxs]
    have hm : 0≤morseNorm 5 y := norm_nonneg _
    have hb : 0≤(A.qI p).r*‖b.val‖ := mul_nonneg (A.qI p).r_pos.le (norm_nonneg _)
    nlinarith
  have hyR : morseNorm 5 y≤(F.interior.D p.val).R := by
    rw [←hcoordinate]
    exact t.property.trans ((A.qI p).R₂_le.trans (A.sameI p).2.2.2)
  have hv : g w=morseNormalForm (F.interior.hk p.val) c y := by
    rw [hw]
    exact ((F.interior.D p.val).normalForm_on y hyR).trans
      (congrArg (fun a : ℝ => morseNormalForm (F.interior.hk p.val) a y) p.property)
  have hr2 : (A.qI p).r^2=A.b/4 := by
    rw [(A.ratiosI p).2.1,div_pow,Real.sq_sqrt A.positive.le]
    ring
  have hvalue : g w=c+(A.b/8)*‖b.val‖^2 := by
    rw [hv,morseNormalForm_split]
    dsimp only [y]
    rw [negPart_recombine,posPart_recombine,norm_zero,zero_pow (by decide : 2≠0),sub_zero,
      norm_smul,Real.norm_eq_abs,abs_of_pos (A.qI p).r_pos,hxs,mul_pow,hr2]
    ring
  exact ⟨hw,hi,hn,hp,hnorm,hvalue⟩

end Poincare4D.ActualInitialCocoreAxis
