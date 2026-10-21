import NativeBridgeClassification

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
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

/-- Native original index-one arm dichotomy. The actual terminal theorem
and stable-slice shrinking rule out capture at another index-one point
using the stated real positive-time trajectory avoidance. -/
theorem leftSphere_direct (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : 0<ρ)
    (hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
    (harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (hk : (D.chart q hq).k=1) :
    ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      x∈F.bottom ∨ ∃ p hp,(D.chart p hp).k=0 ∧ x∈F.indexZeroBasin p hp := by
  intro x hx
  rcases F.leftSphere_terminal hg (terminal_epsilon_bounds D q hq).1 hq
      (terminal_epsilon_bounds D q hq).2.2 hx with hb | ⟨p,hp,hpq,hlt,hcap⟩
  · exact Or.inl hb
  · rcases Nat.eq_zero_or_pos (D.chart p hp).k with hkp | hkp
    · exact Or.inr ⟨p,hp,hkp,by rwa [← F.nativeCaptured_index_zero_eq_basin hkp]⟩
    · have hkp1 : (D.chart p hp).k=1 := by
        by_contra hne
        have hindex : (D.chart q hq).k<(D.chart p hp).k := by omega
        exact (not_lt_of_gt hlt) (hidx q hq p hp hindex)
      obtain ⟨T,hT⟩ := F.nativeCaptured_eventually_small hcap hρ
      have hentry : F.flow (max T 0) x∈(D.chart p hp).χ '' {y | morseNorm 5 y<ρ} :=
        image_mono (fun y hy => hy.1) (hT (max T 0) (le_max_left _ _))
      exact False.elim (harm p hp q hq hkp1 hk hlt x hx (max T 0) (le_max_right _ _) hentry)

/-- The actual finite two-arm bridge witness. This does not assert a
cancellation, transverse stable/unstable disks, or an isolated pair. -/
def nativeGoodPair (p q : CappedCylinder (U:Set P)) (hp : p∈crit) (hq : q∈crit) : Prop :=
  (D.chart p hp).k=0 ∧ ∃ hk : (D.chart q hq).k=1,∃ i : Fin 2,
    (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk (terminalEpsilon D q) i)
      ∈F.indexZeroBasin p hp ∧
    (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk (terminalEpsilon D q) (i+1))
      ∉F.indexZeroBasin p hp

theorem nativeArmsAgree_of_not_goodPair (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : 0<ρ)
    (hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
    (harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
    (hnb : ∀ p q hp hq,¬F.nativeGoodPair p q hp hq) : F.nativeArmsAgree := by
  intro q hq hk
  set d := D.chart q hq with hd
  have hmemS : ∀ i,d.χ (NativeBridgeArmGeometry.armPt d hk (terminalEpsilon D q) i)
      ∈d.χ '' d.leftModelSphere (terminalEpsilon D q) := fun i =>
    ⟨_,NativeBridgeArmGeometry.armPt_mem_leftModelSphere d hk
      (terminal_epsilon_bounds D q hq).1.le i,rfl⟩
  have hdir := F.leftSphere_direct hg hρ hidx harm hq hk
  have hiff : ∀ p hp,(D.chart p hp).k=0 → ∀ i,
      d.χ (NativeBridgeArmGeometry.armPt d hk (terminalEpsilon D q) i)∈F.indexZeroBasin p hp →
      d.χ (NativeBridgeArmGeometry.armPt d hk (terminalEpsilon D q) (i+1))∈F.indexZeroBasin p hp := by
    intro p hp hkp i hi
    by_contra h
    exact hnb p q hp hq ⟨hkp,hk,i,hi,h⟩
  have h11 : (1:Fin 2)+1=0 := by decide
  have h01 : (0:Fin 2)+1=1 := by decide
  rcases hdir _ (hmemS 0) with hb | ⟨p,hp,hkp,hbas⟩
  · left
    intro i
    fin_cases i
    · exact hb
    · rcases hdir _ (hmemS 1) with hb' | ⟨p,hp,hkp,hbas'⟩
      · exact hb'
      · exfalso
        have h := hiff p hp hkp 1 hbas'
        rw [h11] at h
        exact Set.disjoint_left.mp (F.disjoint_bottom_basin hg hkp) hb h
  · right
    refine ⟨p,hp,hkp,fun i => ?_⟩
    fin_cases i
    · exact hbas
    · have h := hiff p hp hkp 0 hbas
      rwa [h01] at h

/-- The native original-flow bridge theorem under the original substantive
geometric inputs. Arms agreement is proved from the no-bridge alternative,
not assumed. Connectedness and same-index trajectory avoidance are explicit
remaining actual inputs, not outputs of the original realization. -/
theorem exists_bridge (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : 0<ρ)
    (hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
    (harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
    (hinj : InjOn g (crit:Set (CappedCylinder (U:Set P))))
    (hconn : ConnectedSpace (g ⁻¹' Icc a b)) (ha : (g ⁻¹' {a}).Nonempty)
    {p₀ : CappedCylinder (U:Set P)} (hp₀ : p₀∈crit) (hk₀ : (D.chart p₀ hp₀).k=0) :
    ∃ p q hp hq,F.nativeGoodPair p q hp hq := by
  by_contra hnb
  push Not at hnb
  have harms := F.nativeArmsAgree_of_not_goodPair hg hρ hidx harm hnb
  obtain ⟨cls,hbot,hbas,hflow,hloc⟩ := F.exists_cls hg hinj harms
  have hlc : IsLocallyConstant (fun z : (g ⁻¹' Icc a b) => cls z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuousAt_subtype_val.eventually (hloc z z.2)
  obtain ⟨x,hx⟩ := ha
  have hxa : g x=a := hx
  have hab : a≤b := (D.f_mem_Ioo p₀ hp₀).1.le.trans (D.f_mem_Ioo p₀ hp₀).2.le
  have h1 : cls p₀=some p₀ := hbas p₀ hp₀ hk₀ p₀ ⟨0,le_rfl,by
    rw [F.flow_zero]
    exact (D.chart p₀ hp₀).p_mem_image_lt (D.rm_pos p₀ hp₀)⟩
  have h2 : cls x=none := hbot x (F.mem_bottom_of_le hg hab hxa.le)
  have : ConnectedSpace (g ⁻¹' Icc a b) := hconn
  have heq := hlc.apply_eq_of_preconnectedSpace
    ⟨p₀,Ioo_subset_Icc_self (D.f_mem_Ioo p₀ hp₀)⟩ ⟨x,by change g x ∈ Icc a b; rw [hxa]; exact left_mem_Icc.mpr hab⟩
  rw [h1,h2] at heq
  exact Option.some_ne_none _ heq

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
