import H3OriginalCircleNullityRaw

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (pathToCircle_nullhomotopic_iff)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.Section10Skeleton (W inc)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

private theorem physicalLoop_mem_first_level (B : BSystem T i) (p : SheetPair B.signs)
    (t : unitInterval) : (physicalLoop p t).val ∈ T.N i 1 := by
  have ha (v : unitInterval) : (B.a p.j (p.aArc v)).val ∈ T.N i 1 := by
    apply T.Nnested i 0
    change (B.a p.j (p.aArc v)).val ∈ T.N i 0
    rw [T.Nfirst i, B.a_eq]
    exact ((Bc.raw.Bhandles i).ascending p.j (p.aArc v)).property
  rw [physicalLoop, Path.trans_apply]
  split
  · exact B.d_first p.k _
  · exact ha _

/-- The original physical loop stays in N1 and becomes based-null in N2. -/
theorem originalCircleNullity_holds (B : BSystem T i) (p : SheetPair B.signs) :
    originalCircleNullityTarget B p := by
  let x : T.N i 1 := ⟨(B.d p.k p.first.x).val, B.d_first p.k p.first.x⟩
  let q : Path x x :=
    { toFun := fun t => ⟨(physicalLoop p t).val, physicalLoop_mem_first_level B p t⟩
      continuous_toFun := (continuous_subtype_val.comp (physicalLoop p).continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        exact congrArg (fun y : T.N i 7 => y.val) (physicalLoop p).source
      target' := by
        apply Subtype.ext
        exact congrArg (fun y : T.N i 7 => y.val) (physicalLoop p).target }
  let f : C(T.N i 1, T.N i 2) := inc _ _ (T.Nnested i 1)
  let g : C(T.N i 2, T.N i 7) := inc _ _ (levelTwoInFinal T i)
  have h₂ : (q.map f.continuous).Homotopic (Path.refl (f x)) := by
    apply Path.Homotopic.Quotient.eq.mp
    exact congrArg CategoryTheory.End.asHom
      (T.Ndeath i 1 x (FundamentalGroup.fromPath ⟦q⟧))
  have h₇ : (physicalLoop p).Homotopic (Path.refl (B.d p.k p.first.x)) := by
    have hm := h₂.map g
    have hmap : (q.map f.continuous).map g.continuous = physicalLoop p := by
      apply DFunLike.ext
      intro t
      exact Subtype.ext rfl
    have hconst : (Path.refl (f x)).map g.continuous = Path.refl (B.d p.k p.first.x) := by
      apply DFunLike.ext
      intro t
      exact Subtype.ext rfl
    rw [hmap, hconst] at hm
    exact hm
  exact ⟨x, q, rfl, fun _ => rfl, h₂, fun _ => Subtype.ext rfl, h₇,
    (pathToCircle_nullhomotopic_iff (physicalLoop p)).mpr h₇⟩

/-- The old filling input is supplied on the already selected pair and circle. -/
theorem physicalCircle_nullhomotopic (B : BSystem T i) (p : SheetPair B.signs) :
    (physicalCircle p).Nullhomotopic := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := originalCircleNullity_holds B p
  exact h

end Poincare4D.H3.OriginalSheetPair
