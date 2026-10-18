import JointRoundingSupports

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseSlabCrossing BoundaryCompatibleSeed

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Constructed output for the same original critical chart. The final family
regularity is conditional only on the ORIGINAL band being isolated and the
ORIGINAL two end restrictions being regular there. No upper comparison map
is asserted here. -/
structure InteriorRounding
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    {k : ℕ} {hk : k≤5} {c : ℝ} (D : MorseChart 5 k hk c fiveModel g)
    (S : Set (CappedCylinder (U:Set P))) (a : ℝ) where
  q : RoundingData (roundingChart D) a
  attachment : Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) q) ≃ₜ
    SublevelSpace (roundedFunction (roundingChart D) q) c
  lower_point : ∀x, (attachment (Handle.lower (roundingAttaching (roundingChart D) q) x)).val =
    morseCapRoundedLowerRound hk c q.ε q.r q.δ q.θ (roundingChart D) x.val
  handle_point : ∀d, (attachment (Handle.cell (roundingAttaching (roundingChart D) q) d)).val =
    handleRoundEmbedding hk c q.ε q.r q.δ q.θ (roundingChart D) d
  lower_outside : ∀x, x.val∉D.χ.target →
    (attachment (Handle.lower (roundingAttaching (roundingChart D) q) x)).val=x.val
  protected_preimage : ∀T⊆S, ∀z, (attachment z).val∈T ↔
    ∃x, x.val∈T ∧ z=Handle.lower (roundingAttaching (roundingChart D) q) x
  inverse_protected : ∀z : SublevelSpace (roundedFunction (roundingChart D) q) c,
    z.val∈S → ∃hx : g z.val≤c-q.ε,
    attachment.symm z=Handle.lower (roundingAttaching (roundingChart D) q) ⟨z.val,hx⟩
  native_smooth : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
    (roundedFunction (roundingChart D) q)
  region_inside_original_handle : roundingRegion (roundingChart D) q ⊆ range (ProperMorseHandleAttachment.closedHandle D)
  compact_perturbation : IsCompact (tsupport (fun x=>roundedFunction (roundingChart D) q x-(g x+q.ε)))
  compact_sublevels : ∀t : ℝ, IsCompact {x | roundedFunction (roundingChart D) q x≤t}
  protected_neighborhood : ∃O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ S⊆O ∧
    EqOn (roundedFunction (roundingChart D) q) (fun x=>g x+q.ε) O ∧
    ∀s, EqOn (comparisonFamily (roundingChart D) q s) (fun x=>g x-c+q.ε*(1-2*s)) O
  native_family_smooth :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : CappedCylinder (U:Set P)×ℝ => comparisonFamily (roundingChart D) q z.2 z.1)
  compact_family_strip : IsCompact {z : CappedCylinder (U:Set P)×ℝ |
    |comparisonFamily (roundingChart D) q z.2 z.1|≤2*q.τ ∧ z.2∈Icc 0 1}
  deep_separation : ∀x, g x≤c-q.ε-(q.r^2+q.δ)/2 →
    (∀s∈Icc (0:ℝ) 1, 2*q.τ < |comparisonFamily (roundingChart D) q s x|) ∧
    (comparisonFamily (roundingChart D) q 0 x≤0 ↔ comparisonFamily (roundingChart D) q 1 x≤0)
  native_family_regular :
    (∀x,g x∈Icc (c-a) (c+a) → x=D.p ∨ ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) →
    ∀s∈Icc (0:ℝ) 1, ∀x, |comparisonFamily (roundingChart D) q s x|≤2*q.τ →
      ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (comparisonFamily (roundingChart D) q s) x
  bottom_value : ∀s x, comparisonFamily (roundingChart D) q s (bottom (U:Set P) x) =
    f₀ x-c+q.ε*(1-2*s)
  top_value : ∀s x, comparisonFamily (roundingChart D) q s (top (U:Set P) x) =
    f₁ x-c+q.ε*(1-2*s)
  end_family_regular :
    (∀x,f₀ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) →
    (∀x,f₁ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) →
    (∀s∈Icc (0:ℝ) 1, ∀x, |comparisonFamily (roundingChart D) q s (bottom (U:Set P) x)|≤2*q.τ →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) (fun y:P=>comparisonFamily (roundingChart D) q s (bottom (U:Set P) y)) x) ∧
    (∀s∈Icc (0:ℝ) 1, ∀x, |comparisonFamily (roundingChart D) q s (top (U:Set P) x)|≤2*q.τ →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) (fun y:U=>comparisonFamily (roundingChart D) q s (top (U:Set P) y)) x)
  product_germs : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
    range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧ (∀z∈NT,z.val.1∈U) ∧
    EqOn g (bottomForm U f₀) NB ∧ EqOn g (topForm U f₁) NT ∧
    EqOn (roundedFunction (roundingChart D) q) (fun z=>bottomForm U f₀ z+q.ε) NB ∧
    EqOn (roundedFunction (roundingChart D) q) (fun z=>topForm U f₁ z+q.ε) NT ∧
    (∀s,EqOn (comparisonFamily (roundingChart D) q s) (fun z=>bottomForm U f₀ z-c+q.ε*(1-2*s)) NB) ∧
    (∀s,EqOn (comparisonFamily (roundingChart D) q s) (fun z=>topForm U f₁ z-c+q.ε*(1-2*s)) NT)

omit [T2Space P] in
/-- Concrete nonempty rounded target, supplied by the image of the center of
an actual standard handle; no nonempty critical stratum is invented. -/
theorem InteriorRounding.rounded_nonempty
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {k : ℕ} {hk : k≤5} {c a : ℝ} {D : MorseChart 5 k hk c fiveModel g}
    {S : Set (CappedCylinder (U:Set P))} (T : InteriorRounding U g f₀ f₁ D S a) :
    Nonempty (SublevelSpace (roundedFunction (roundingChart D) T.q) c) := by
  let d : StandardHandle k (5-k) := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  exact ⟨T.attachment (Handle.cell (roundingAttaching (roundingChart D) T.q) d)⟩

/-- Every actual selected interior critical point has a constructed rounded
attachment, including both extreme indices and all equal-critical-value cases. -/
theorem exists_joint_interior_rounding
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hpg : IsProperMap g) (hsub : ∀t : ℝ,IsCompact {x | g x≤t})
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁)
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT)
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ u v N)
    (p : {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x})
    (a : ℝ) (ha : 0<a) :
    Nonempty (InteriorRounding U g f₀ f₁ (F.interior.D p) (protectedEnds U F) a) := by
  let D := F.interior.D p
  let D' := roundingChart D
  obtain ⟨q⟩ := exists_roundingData D a ha
  have hS : Disjoint D'.χ.target (protectedEnds U F) := interior_chart_avoids_ends U F p
  have hends : Disjoint D'.χ.target
      (range (bottom (U:Set P)) ∪ range (top (U:Set P))) := hS.mono_right subset_union_left
  obtain ⟨hv₀,hv₁⟩ := comparison_end_values U D' q hends f₀ f₁ hg₀ hg₁
  obtain ⟨NB,NT,hNB,hNT,hb,ht,hB,hTU,hT⟩ := hforms
  obtain ⟨NB',NT',hNB',hNT',hb',ht',hBB,hTT,hTU',hBr,hTr,hBF,hTF⟩ :=
    comparison_product_germs U D' q hends f₀ f₁ NB NT hNB hNT hb ht hB hTU hT
  exact ⟨{
    q := q
    attachment := roundingHomeomorph D' q hg.continuous
    lower_point := roundingHomeomorph_lower D' q hg.continuous
    handle_point := roundingHomeomorph_cell D' q hg.continuous
    lower_outside := roundingHomeomorph_lower_outside D' q hg.continuous
    protected_preimage := fun T hT=>roundingHomeomorph_protected D' q hg.continuous T (hS.mono_right hT)
    inverse_protected := roundingHomeomorph_inverse_protected D' q hg.continuous _ hS
    native_smooth := contMDiff_rounded_native U D' q hg
    region_inside_original_handle := roundingRegion_inside_original_handle D q
    compact_perturbation := isCompact_rounding_perturbation U D' q
    compact_sublevels := isCompact_rounded_sublevel U D' q hg hsub
    protected_neighborhood := exists_rounding_complement U D' q _ hS
    native_family_smooth := contMDiff_comparison_native U D' q hg
    compact_family_strip := isCompact_comparisonFamily_strip D' q
      ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mpr hg)
      (hpg.isCompact_preimage isCompact_Icc)
    deep_separation := fun x hx=>comparisonFamily_deep D' q hx
    native_family_regular := fun hu=>comparison_native_no_critical U D' q hg hu
    bottom_value := hv₀
    top_value := hv₁
    end_family_regular := comparison_end_regularity U D' q hends f₀ f₁ hg₀ hg₁ hf₀ hf₁
    product_germs := ⟨NB',NT',hNB',hNT',hb',ht',hTU',hB.mono hBB,hT.mono hTT,hBr,hTr,hBF,hTF⟩ }⟩

/-- A property produced for the actual joint families, with no attachment or
comparison map in its hypotheses. -/
def HasJointRoundedAttachments (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (ℓ : ℕ→ℝ) : Prop :=
  ∀(N : Set (CappedCylinder (U:Set P))) (j : ℕ)
    (F : JointFamily U g f₀ f₁ (ℓ j) (ℓ (j+1)) N) (a : ℝ), 0<a →
    ∃T : (p : {x | g x∈Icc (ℓ j) (ℓ (j+1)) ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}) →
      InteriorRounding U g f₀ f₁ (F.interior.D p) (protectedEnds U F) a,
      Pairwise (fun p p' => Disjoint (roundingRegion (roundingChart (F.interior.D p)) (T p).q)
        (roundingRegion (roundingChart (F.interior.D p')) (T p').q)) ∧
      IsCompact (⋃p,roundingRegion (roundingChart (F.interior.D p)) (T p).q) ∧
      Disjoint (⋃p,roundingRegion (roundingChart (F.interior.D p)) (T p).q) (protectedEnds U F)

end Poincare4D.NativeCriticalAttachment
