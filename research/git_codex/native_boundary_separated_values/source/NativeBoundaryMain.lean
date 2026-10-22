import NativeBoundaryFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctFamilyTargets NativeDistinctAssembly
open NativeBoundaryTargets NativeBoundaryFamily
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Use the SAME sealed spatial assembly. Its value at each original
critical point is exactly the chosen single-shift value, which now avoids
every original end-event value. -/
theorem assembled_end_separated {D₀ : OriginalMorseData U g f₀ f₁} (A : SpatialFamily D₀)
    (ha : ∀ p,A.h p p.val∉endValues f₀ f₁) : EndSeparated g (assembled A) f₀ f₁ := by
  intro p hp
  have hn : assembled A p∉endValues f₀ f₁ := by
    rw [assembled_on_centre A ⟨p,hp⟩]
    exact ha ⟨p,hp⟩
  constructor
  · intro x hx he
    exact hn (Or.inl ⟨x,hx,he.symm⟩)
  · intro x hx he
    exact hn (Or.inr ⟨x,hx,he.symm⟩)

/-- TRUE raw Final. All actual family/patch/record construction is internal;
the original end functions stay fixed and may have coincident event values. -/
theorem nativeBoundarySeparatedValuesTarget_holds :
    nativeBoundarySeparatedValuesTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro _resident D₀
  obtain ⟨A,ha⟩ := exists_separated_family D₀
  exact ⟨assembled A,assembledData A,
    ⟨assembled_critical A,assembled_index A,endOpen A,endOpen_open A,ends_in_open A,eqOn_endOpen A⟩,
    assembled_small A,assembled_injective A,assembled_end_separated A ha⟩

/-- A punctured COMMON gap plus proved centre end-regularity gives the
entire closed three-stratum event window. The quantitative separation clause
also permits a disjoint numerical family without ordering indices globally. -/
theorem exists_strong_isolated_window {h : CappedCylinder (U:Set P)→ℝ}
    (Dh : OriginalMorseData U h f₀ f₁) (hinj : InjOn h (criticalSet h))
    (p : CappedCylinder (U:Set P)) (hp : IsCriticalPointAt nativeModel h p)
    (hbottom : ∀ x,IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x→h p≠f₀ x)
    (htop : ∀ x,IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x→h p≠f₁ x) :
    ∃ δ : ℝ,IsolatedEventWindow h f₀ f₁ p δ ∧ δ≤1/4 ∧
      ∀ q,IsCriticalPointAt nativeModel h q→q≠p→4*δ≤|h q-h p| := by
  obtain ⟨η,hη,hη1,H⟩ := ActualIsolatedCriticalValueGap.exists_original_morse_punctured_gap Dh (h p)
  let δ := η/4
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδ1 : δ≤1 := by dsimp [δ];linarith
  have hδ4 : δ≤1/4 := by dsimp [δ];linarith
  have inside : ∀ t∈Icc (h p-δ) (h p+δ),|t-h p|<η := by
    intro t ht
    dsimp [δ] at ht
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hlo : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p-δ) :=
    H _ (inside _ ⟨le_rfl,by linarith⟩) (by linarith)
  have hhi : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p+δ) :=
    H _ (inside _ ⟨by linarith,le_rfl⟩) (by linarith)
  refine ⟨δ,⟨hδ,hδ1,hlo,hhi,ActualRelativeIndexOrdering.original_morse_strip Dh (by linarith) hlo hhi,?_,?_,?_⟩,hδ4,?_⟩
  · intro x
    constructor
    · rintro ⟨hx,hc⟩
      have he : h x=h p := by
        by_contra hn
        exact (H _ (inside _ hx) hn).1 x rfl hc
      exact hinj hc hp he
    · rintro rfl
      exact ⟨⟨by linarith,by linarith⟩,hp⟩
  · intro x hx hc
    by_cases he : f₀ x=h p
    · exact hbottom x hc he.symm
    · exact (H _ (inside _ hx) he).2.1 x rfl hc
  · intro x hx hc
    by_cases he : f₁ x=h p
    · exact htop x hc he.symm
    · exact (H _ (inside _ hx) he).2.2 x rfl hc
  · intro q hq hn
    have hneq : h q≠h p := fun he=>hn (hinj hq hp he)
    have hnlt : ¬|h q-h p|<η := fun hh=>(H _ hh hneq).1 q rfl hq
    dsimp [δ]
    linarith [le_of_not_gt hnlt]

/-- TRUE original-data CP2, with actual single-interior-critical slabs and
NO bottom/top critical event anywhere in their closed windows. -/
theorem nativeBoundaryIsolatedWindowsTarget_holds :
    nativeBoundaryIsolatedWindowsTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro _resident D₀
  obtain ⟨h,Dh,H,hs,hi,he⟩ := nativeBoundarySeparatedValuesTarget_holds D₀
  have hinj : InjOn h (criticalSet h) := by
    intro x hx y hy heq
    exact hi ((H.critical x).mp hx) ((H.critical y).mp hy) heq
  refine ⟨h,Dh,H,hs,hi,he,?_⟩
  intro p hp
  have hends := he p ((H.critical p).mp hp)
  obtain ⟨δ,hW,_,_⟩ := exists_strong_isolated_window Dh hinj p hp hends.1 hends.2
  exact ⟨δ,hW⟩

#print axioms nativeBoundarySeparatedValuesTarget_holds
#print axioms nativeBoundaryIsolatedWindowsTarget_holds
end Poincare4D.NativeBoundaryMain
