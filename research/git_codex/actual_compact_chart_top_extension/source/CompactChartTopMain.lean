import CompactChartTopCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCompactChartTopExtension
open Set Function Filter Topology

/-- The existing genuine TOP family supplier handles the joint gluing. Only
the partial-chart source-subtype bridge and exact requested equations are new. -/
theorem compactChartTopExtensionTarget_holds : compactChartTopExtensionTarget := by
  intro E X P _ _ _ _ e Phi hPhi hPhiInv K hK hKs hfix
  have hfixi := inverse_fixed_outside Phi hfix
  have hmap (p : P) : MapsTo (Phi p) e.source e.source :=
    ActualCompactChartAmbientExtension.coordinate_preserves_carrier
      (Phi p).injective hKs (hfix p)
  have hmi (p : P) : MapsTo (Phi p).symm e.source e.source :=
    ActualCompactChartAmbientExtension.coordinate_preserves_carrier
      (Phi p).symm.injective hKs (hfixi p)
  let D := sourceFamily e Phi hmap hmi
  let j : e.source → X := fun z => e z
  let Ks : Set e.source := (Subtype.val : e.source → E) ⁻¹' K
  have hj : IsOpenEmbedding j := e.isOpenEmbedding_restrict
  have hDfix (p : P) (z : e.source) (hz : z∉Ks) : D p z=z := by
    apply Subtype.ext
    exact hfix p z hz
  obtain ⟨H,hH,hOff,hJoint,hJointInv,hId⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding
      hj D (source_compact e hK hKs) hDfix
      (sourceFamily_joint_forward e Phi hmap hmi hPhi)
      (sourceFamily_joint_inverse e Phi hmap hmi hPhiInv)
  have hConj (p : P) (z : E) (hz : z∈e.source) : H p (e z)=e (Phi p z) :=
    hH p ⟨z,hz⟩
  have hConjInv (p : P) (z : E) (hz : z∈e.source) :
      (H p).symm (e z)=e ((Phi p).symm z) := by
    apply (H p).injective
    rw [(H p).apply_symm_apply, hConj p _ (hmi p hz), (Phi p).apply_symm_apply]
  have hOutside (p : P) (x : X) (hx : x∉e '' K) :
      H p x=x ∧ (H p).symm x=x := by
    have hf : H p x=x := hOff p x (by
      change x∉(fun z : e.source => e z) '' ((Subtype.val : e.source → E) ⁻¹' K)
      rw [source_image e K hKs]
      exact hx)
    refine ⟨hf,?_⟩
    apply (H p).injective
    rw [(H p).apply_symm_apply,hf]
  have hImageTarget : e '' K⊆e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hKs hz)
  have hCompact : IsCompact (e '' K) :=
    hK.image_of_continuousOn (e.continuousOn.mono hKs)
  refine ⟨{
    H := H
    joint_forward := hJoint
    joint_inverse := hJointInv
    coordinate_source := hmap
    coordinate_inverse_source := hmi
    coordinate_K := fun p => ActualCompactChartAmbientExtension.coordinate_preserves_carrier
      (Phi p).injective (Subset.refl K) (hfix p)
    coordinate_inverse_K := fun p => ActualCompactChartAmbientExtension.coordinate_preserves_carrier
      (Phi p).symm.injective (Subset.refl K) (hfixi p)
    coordinate_inverse_fixed := hfixi
    chart_formula := ?_
    inverse_chart_formula := ?_
    conjugate := hConj
    conjugate_inverse := hConjInv
    identity := fun p hp => hId p (sourceFamily_identity e Phi hmap hmi p hp)
    fixed_coordinate := ?_
    inverse_fixed_coordinate := ?_
    support_compact := hCompact
    support_closed := hCompact.isClosed
    support_in_target := hImageTarget
    outside_support := hOutside }⟩
  · intro p x
    classical
    change H p x=(if x∈e.target then e (Phi p (e.symm x)) else x)
    by_cases hx : x∈e.target
    · rw [ite_eq_left hx]
      simpa only [e.right_inv hx] using hConj p (e.symm x) (e.map_target hx)
    · rw [ite_eq_right hx]
      exact (hOutside p x (fun hm => hx (hImageTarget hm))).1
  · intro p x
    classical
    change (H p).symm x=(if x∈e.target then e ((Phi p).symm (e.symm x)) else x)
    by_cases hx : x∈e.target
    · rw [ite_eq_left hx]
      simpa only [e.right_inv hx] using hConjInv p (e.symm x) (e.map_target hx)
    · rw [ite_eq_right hx]
      exact (hOutside p x (fun hm => hx (hImageTarget hm))).2
  · intro p z hz hfixed
    rw [hConj p z hz,hfixed]
  · intro p z hz hfixed
    apply (H p).injective
    rw [(H p).apply_symm_apply,hConj p z hz,hfixed]

end Poincare4D.ActualCompactChartTopExtension
#print axioms Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds
