import InputsSupplier
import FiniteCriticalValueBuffer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.CountableMorseSupplier
open ProperCobordism ProperJointHandles ControlledMorseLevels
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport CountableBufferedAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Original smooth Morse and physical-end product-neighborhood data.
No tower, selected levels, buffered intervals, JointFamily or desired map is a field. -/
structure OriginalMorseData (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) where
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g
  proper : IsProperMap g
  sublevels : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a}
  morse : ∀x, IsCriticalPointAt nativeModel g x → IsNondegenerateCriticalPointAt nativeModel g x
  finite : ∀K : Set (CappedCylinder (U:Set P)), IsCompact K →
    {x | x∈K ∧ IsCriticalPointAt nativeModel g x}.Finite
  bottom_smooth : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₀
  bottom_proper : IsProperMap f₀
  bottom_morse : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x →
    IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x
  top_smooth : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₁
  top_proper : IsProperMap f₁
  top_morse : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x →
    IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x
  neighborhood : Set (CappedCylinder (U:Set P))
  neighborhood_open : IsOpen neighborhood
  boundary_in : nativeModel.boundary (CappedCylinder (U:Set P)) ⊆ neighborhood
  noncritical : ∀x∈neighborhood, ¬IsCriticalPointAt nativeModel g x
  bottom_neighborhood : Set (CappedCylinder (U:Set P))
  top_neighborhood : Set (CappedCylinder (U:Set P))
  bottom_open : IsOpen bottom_neighborhood
  top_open : IsOpen top_neighborhood
  bottom_in : range (bottom (U:Set P)) ⊆ bottom_neighborhood
  top_in : range (top (U:Set P)) ⊆ top_neighborhood
  bottom_form : EqOn g (fun z => f₀ z.val.1+(z.val.2:ℝ)) bottom_neighborhood
  top_form : EqOn g (fun z => if hp:z.val.1∈U then
    f₁ ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0) top_neighborhood

def RegularAt (t : ℝ) : Prop :=
  (∀x, g x=t → ¬IsCriticalPointAt nativeModel g x) ∧
  (∀x, f₀ x=t → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
  (∀x, f₁ x=t → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem regularAt_iff_not_bad (t : ℝ) :
    RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t ↔ t∉badValues U g f₀ f₁ := by
  constructor
  · rintro ⟨hG,hB,hT⟩ h
    rcases h with (⟨x,hx,hxt⟩|⟨x,hx,hxt⟩)|⟨x,hx,hxt⟩
    · exact hG x hxt hx
    · exact hB x hxt hx
    · exact hT x hxt hx
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x hx hc
      exact h (Or.inl (Or.inl ⟨x,hc,hx⟩))
    · intro x hx hc
      exact h (Or.inl (Or.inr ⟨x,hc,hx⟩))
    · intro x hx hc
      exact h (Or.inr ⟨x,hc,hx⟩)

omit [T2Space P] in
/-- Every actual regular level has an entire closed regular right buffer
strictly before the next level. All three ORIGINAL critical loci are excluded. -/
theorem exists_regular_buffer (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (hab : a<b) (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a) :
    ∃s : ℝ, a<s ∧ s<b ∧ ∀t∈Icc a s, RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := by
  have hfin := badValues_locally_finite U g f₀ f₁ D.proper D.finite
    D.bottom_smooth D.bottom_proper D.bottom_morse D.top_smooth D.top_proper D.top_morse a b
  obtain ⟨s,has,hsb,hdis⟩ := FiniteCriticalValueBuffer.exists_right_buffer hab hfin
    ((regularAt_iff_not_bad a).mp ha)
  refine ⟨s,has,hsb,?_⟩
  intro t ht
  apply (regularAt_iff_not_bad t).mpr
  exact fun hbad => Set.disjoint_left.mp hdis ht hbad

/-- Given the already proved original cofinal common regular levels, produce
all buffers and every original joint handle family internally. In particular
neither F_n nor a desired source tower is supplied by the caller. -/
theorem exists_morse_inputs_of_levels (D : OriginalMorseData U g f₀ f₁)
    (ℓ : ℕ→ℝ) (hmono : StrictMono ℓ) (hcofinal : ∀c : ℝ, ∃n, c<ℓ n)
    (hregular : ∀n, RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (ℓ n)) :
    ∃A : MorseInputs U g f₀ f₁, A.level=ℓ ∧ A.neighborhood=D.neighborhood := by
  classical
  have hbuffer (n : ℕ) := exists_regular_buffer D (hmono (Nat.lt_succ_self n)) (hregular n)
  let s : ℕ→ℝ := fun n => (hbuffer n).choose
  have hs (n : ℕ) : ℓ n<s n ∧ s n<ℓ (n+1) ∧
      ∀t∈Icc (ℓ n) (s n), RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := (hbuffer n).choose_spec
  have hsr (n : ℕ) : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (s n) :=
    (hs n).2.2 _ ⟨(hs n).1.le,le_rfl⟩
  have hF (n : ℕ) : Nonempty (JointFamily U g f₀ f₁ (s n) (ℓ (n+1)) D.neighborhood) :=
    exists_joint_family U g D.smooth D.morse D.sublevels D.finite
      f₀ D.bottom_smooth D.bottom_proper D.bottom_morse
      f₁ D.top_smooth D.top_proper D.top_morse
      D.neighborhood D.neighborhood_open D.boundary_in D.noncritical
      D.bottom_neighborhood D.top_neighborhood D.bottom_open D.top_open D.bottom_in D.top_in
      D.bottom_form D.top_form (s n) (ℓ (n+1))
      (hsr n).1 (hregular (n+1)).1
      (hsr n).2.1 (hregular (n+1)).2.1 (hsr n).2.2 (hregular (n+1)).2.2
  let A : MorseInputs U g f₀ f₁ := {
    level := ℓ
    buffer := s
    lower := fun n => (hs n).1
    upper := fun n => (hs n).2.1
    cofinal := hcofinal
    neighborhood := D.neighborhood
    family := fun n => (hF n).some
    ends := fun n => ⟨(hsr n).1,(hregular (n+1)).1,
      (hsr n).2.1,(hregular (n+1)).2.1,(hsr n).2.2,(hregular (n+1)).2.2⟩
    regular := fun n x hx => ((hs n).2.2 (g x) hx).1 x rfl
    bottom_regular := fun n x hx => ((hs n).2.2 (f₀ x) hx).2.1 x rfl
    top_regular := fun n x hx => ((hs n).2.2 (f₁ x) hx).2.2 x rfl }
  exact ⟨A,rfl,rfl⟩

/-- Original-data supplier: existing controlled-level machinery constructs
the levels, and the previous theorem constructs the buffers and actual F_n.
The five original whole-time/loop controls are retained, not re-assumed. -/
theorem exists_actual_morse_inputs (D : OriginalMorseData U g f₀ f₁)
    (H J : C(unitInterval × CappedCylinder (U:Set P),CappedCylinder (U:Set P)))
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (hK : ∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
      H J (K n) (K (n+1))) :
    ∃A : MorseInputs U g f₀ f₁,
      A.neighborhood=D.neighborhood ∧
      ∃Q : CompactExhaustion (CappedCylinder (U:Set P)),
        (∀n, Q n={x | g x≤A.level n}) ∧ (∀n, K n⊆interior (Q n)) ∧
        ∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
          H J (Q n) (Q (n+1)) := by
  obtain ⟨ℓ,Q,hmono,habove,hQ,hKQ,hctrl,hreg⟩ :=
    exists_capped_common_regular_controlled_levels U H J K hK D.smooth D.proper
      D.sublevels D.finite D.bottom_smooth D.bottom_proper D.bottom_morse
      D.top_smooth D.top_proper D.top_morse
  have hcofinal (c : ℝ) : ∃n, c<ℓ n := by
    obtain ⟨n,hn⟩ := exists_nat_gt c
    exact ⟨n,hn.trans (habove n)⟩
  obtain ⟨A,hA,hN⟩ := exists_morse_inputs_of_levels D ℓ hmono hcofinal hreg
  refine ⟨A,hN,Q,?_,hKQ,hctrl⟩
  intro n
  simpa only [hA] using hQ n

end Poincare4D.CountableMorseSupplier
