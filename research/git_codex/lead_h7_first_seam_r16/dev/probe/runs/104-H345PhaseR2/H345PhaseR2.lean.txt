import H345MotionR2

/-! First-half laws on N1 and second-half laws on N7. The added part
of N7 is a separate geometric attachment. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R2

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5PortBridge H3

theorem time_halves (t : unitInterval) :
    (∃ s, firstHalf s = t) ∨ ∃ s, secondHalf s = t := by
  by_cases h : t.val ≤ 1/2
  · let s : unitInterval := ⟨2*t.val, by constructor <;> linarith [t.property.1]⟩
    exact Or.inl ⟨s, Subtype.ext (by change (2*t.val)/2 = t.val; ring)⟩
  · let s : unitInterval := ⟨2*t.val-1, by constructor <;> linarith [t.property.2]⟩
    exact Or.inr ⟨s, Subtype.ext (by change (1+(2*t.val-1))/2 = t.val; ring)⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {H : H4Read Pk}

abbrev finalBoundary (Pk : PackageR3 B F) (i : ℕ) :=
  Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7)
abbrev cassonBoundary (Pk : PackageR3 B F) (i : ℕ) :=
  Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 1)

/-- Exactly the part of the Casson restriction missing from its N1 laws.
This concerns the added shell and the new boundary, and is independent of H5. -/
structure CassonExtensionLeaf (Pk : PackageR3 B F) : Prop where
  shell : ∀ i t, (Pk.a.bsys i).casson.map t '' (Pk.T.N i 7 \ Pk.T.N i 1) =
    Pk.T.N i 7 \ Pk.T.N i 1
  boundary : ∀ i t x, x ∈ finalBoundary Pk i \ cassonBoundary Pk i →
    (Pk.a.bsys i).casson.map t x = x

theorem casson_small_subset (Pk : PackageR3 B F) (i : ℕ) : Pk.T.N i 1 ⊆ Pk.T.N i 7 :=
  (Pk.T.Nnested i 1).trans ((Pk.T.Nnested i 2).trans ((Pk.T.Nnested i 3).trans
    ((Pk.T.Nnested i 4).trans ((Pk.T.Nnested i 5).trans (Pk.T.Nnested i 6)))))

theorem casson_final_level (c : CassonExtensionLeaf Pk) (i : ℕ) (t : unitInterval) :
    (Pk.a.bsys i).casson.map t '' (Pk.T.N i 7) = Pk.T.N i 7 := by
  have hs : Pk.T.N i 1 ∪ (Pk.T.N i 7 \ Pk.T.N i 1) = Pk.T.N i 7 := by
    ext x
    constructor
    · exact fun h => h.elim (fun hx => casson_small_subset Pk i hx) fun h => h.1
    · intro hx
      by_cases h : x ∈ Pk.T.N i 1
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
  calc
    _ = (Pk.a.bsys i).casson.map t '' (Pk.T.N i 1 ∪ (Pk.T.N i 7 \ Pk.T.N i 1)) :=
      congrArg (fun S => (Pk.a.bsys i).casson.map t '' S) hs.symm
    _ = _ := by rw [image_union, (Pk.a.bsys i).casson_level, c.shell, hs]

theorem casson_final_boundary (c : CassonExtensionLeaf Pk) (i : ℕ) (t : unitInterval)
    (x : W U) (hx : x ∈ finalBoundary Pk i) :
    (Pk.a.bsys i).casson.map t x = x := by
  by_cases h : x ∈ cassonBoundary Pk i
  · exact (Pk.a.bsys i).casson_boundary t x h
  · exact c.boundary i t x ⟨hx,h⟩

theorem whole_level_of_phases (b : BSide Pk H) (c : CassonExtensionLeaf Pk)
    (i : ℕ) (t : unitInterval) : (b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7 := by
  rcases time_halves t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · change (_ : W U → W U) '' _ = _
    rw [show ((b.Bmove i).map (firstHalf s) : W U → W U) =
      ((Pk.a.bsys i).casson.map s : W U → W U) from funext (b.half_casson i s)]
    exact casson_final_level c i s
  · calc
      _ = (b.whitney i).map s '' ((Pk.a.bsys i).casson.map 1 '' (Pk.T.N i 7)) := by
        rw [image_image]
        exact congrArg (fun f : W U → W U => f '' (Pk.T.N i 7))
          (funext (b.half_whitney i s))
      _ = _ := by rw [casson_final_level c, b.level]

theorem whole_boundary_of_phases (b : BSide Pk H) (c : CassonExtensionLeaf Pk)
    (i : ℕ) (t : unitInterval) (x : W U) (hx : x ∈ finalBoundary Pk i) :
    (b.Bmove i).map t x = x := by
  rcases time_halves t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · rw [b.half_casson, casson_final_boundary c i s x hx]
  · rw [b.half_whitney, casson_final_boundary c i 1 x hx, b.boundary i s x hx]

/-- The added-shell requirement is forced by the desired whole laws:
restrict these laws back to the first half and remove its invariant N1. -/
theorem cassonExtension_of_whole (b : BSide Pk H)
    (hL : ∀ i t, (b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)
    (hB : ∀ i t x, x ∈ finalBoundary Pk i → (b.Bmove i).map t x = x) :
    CassonExtensionLeaf Pk where
  shell i t := by
    have he : ((b.Bmove i).map (firstHalf t) : W U → W U) =
        ((Pk.a.bsys i).casson.map t : W U → W U) := funext (b.half_casson i t)
    have h := hL i (firstHalf t)
    rw [he] at h
    rw [image_sdiff ((Pk.a.bsys i).casson.map t).injective, h, (Pk.a.bsys i).casson_level]
  boundary i t x hx :=
    (b.half_casson i t x).symm.trans (hB i (firstHalf t) x hx.1)

/-- Strip a geometric confinement assertion down to the part needed by H6. -/
theorem cassonExtension_of_confinement
    (hS : ∀ i, Disjoint (Pk.T.N i 7 \ Pk.T.N i 1) (Pk.a.bsys i).casson.support)
    (hD : ∀ i, Disjoint (finalBoundary Pk i \ cassonBoundary Pk i)
      (Pk.a.bsys i).casson.support) : CassonExtensionLeaf Pk where
  shell i t := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [(Pk.a.bsys i).casson.fixed_outside t y
        (fun hs => (disjoint_left.mp (hS i)) hy hs)] using hy
    · intro hx
      exact ⟨x,hx,(Pk.a.bsys i).casson.fixed_outside t x
        (fun hs => (disjoint_left.mp (hS i)) hx hs)⟩
  boundary i t x hx :=
    (Pk.a.bsys i).casson.fixed_outside t x (fun hs => (disjoint_left.mp (hD i)) hx hs)

end Poincare4D.H345.R2
