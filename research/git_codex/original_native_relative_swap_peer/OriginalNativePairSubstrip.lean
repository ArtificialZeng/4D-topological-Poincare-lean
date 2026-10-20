import ActualNativePairSwap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
  {f₀:P→ℝ} {f₁:U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open CountableMorseSupplier

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem exists_original_native_pair_substrip (D₀:OriginalMorseData U g f₀ f₁)
    (hinj : InjOn g {x | g x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x}) {p q : (CappedCylinder (U:Set P))}
    (hp : g p ∈ Ioo a b) (hq : g q ∈ Ioo a b) (hcp : DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g p)
    (hcq : DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g q)
    (hadj : ∀ x, g x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x → g x ∉ Ioo (g p) (g q)) :
    ∃ a' b' : ℝ, a < a' ∧ a' < g p ∧ g q < b' ∧ b' < b ∧
      (∀ x, g x = a' ∨ g x = b' → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x) ∧
      ∀ x, g x ∈ Ioo a' b' → DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x → x = p ∨ x = q := by
  classical
  have hS : {x|g x∈Icc a b∧DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x}.Finite :=
    D₀.finite (g ⁻¹' Icc a b) (D₀.proper.isCompact_preimage isCompact_Icc)
  set T := (hS.image g).toFinset with hT
  have hmemT : ∀ x, g x ∈ Icc a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x → g x ∈ T := fun x hx hc =>
    (Set.Finite.mem_toFinset _).2 ⟨x, ⟨hx, hc⟩, rfl⟩
  set A := insert a (T.filter fun v => v < g p) with hA
  set B := insert b (T.filter fun v => g q < v) with hB
  have hAne : A.Nonempty := Finset.insert_nonempty _ _
  have hBne : B.Nonempty := Finset.insert_nonempty _ _
  set a₀ := A.max' hAne with ha₀
  set b₀ := B.min' hBne with hb₀
  have haa₀ : a ≤ a₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hbb₀ : b₀ ≤ b := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have ha₀p : a₀ < g p := by
    rw [ha₀, Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hp.1
    · exact (Finset.mem_filter.1 hy).2
  have hqb₀ : g q < b₀ := by
    rw [hb₀, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hq.2
    · exact (Finset.mem_filter.1 hy).2
  have hlea₀ : ∀ x, g x ∈ Icc a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x → g x < g p → g x ≤ a₀ := fun x hx hc h =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmemT x hx hc, h⟩))
  have hgeb₀ : ∀ x, g x ∈ Icc a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x → g q < g x → b₀ ≤ g x := fun x hx hc h =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmemT x hx hc, h⟩))
  let a':ℝ := (a₀+g p)/2
  let b':ℝ := (g q+b₀)/2
  have ha':a₀<a'∧a'<g p := by dsimp [a'];constructor <;> linarith
  have hb':g q<b'∧b'<b₀ := by dsimp [b'];constructor <;> linarith
  have ha'reg:∀x,g x=a'→¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x := by
    intro x hx hc
    have hxab:g x∈Icc a b := by rw [hx];exact ⟨haa₀.trans ha'.1.le,ha'.2.le.trans hp.2.le⟩
    have hh:=hlea₀ x hxab hc (by rw [hx];exact ha'.2)
    rw [hx] at hh;linarith [ha'.1]
  have hb'reg:∀x,g x=b'→¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x := by
    intro x hx hc
    have hxab:g x∈Icc a b := by rw [hx];exact ⟨hq.1.le.trans hb'.1.le,hb'.2.le.trans hbb₀⟩
    have hh:=hgeb₀ x hxab hc (by rw [hx];exact hb'.1)
    rw [hx] at hh;linarith [hb'.2]
  refine ⟨a', b', haa₀.trans_lt ha'.1, ha'.2, hb'.1, hb'.2.trans_le hbb₀, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ha'reg x hx
    · exact hb'reg x hx
  · intro x hx hc
    have hxab : g x ∈ Icc a b :=
      ⟨(haa₀.trans_lt ha'.1).le.trans hx.1.le, hx.2.le.trans (hb'.2.trans_le hbb₀).le⟩
    have hxab' : g x ∈ Ioo a b :=
      ⟨(haa₀.trans_lt ha'.1).trans hx.1, hx.2.trans (hb'.2.trans_le hbb₀)⟩
    have h1 : g p ≤ g x := by
      refine le_of_not_gt fun h => ?_
      have := hlea₀ x hxab hc h
      linarith [ha'.1, hx.1]
    have h2 : g x ≤ g q := by
      refine le_of_not_gt fun h => ?_
      have := hgeb₀ x hxab hc h
      linarith [hb'.2, hx.2]
    have hnot := hadj x hxab' hc
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact absurd ⟨h1, h2⟩ hnot
      · exact Or.inr (hinj ⟨hxab', hc⟩ ⟨hq, hcq⟩ h2)
    · exact Or.inl (hinj ⟨hxab', hc⟩ ⟨hp, hcp⟩ h1.symm)

end Poincare4D.NativeRelativeCriticalSwap
