import CollarIsolationCore
import SameRichRelative
import GenericMasterStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualProtectedDiskReplacement
open ManifoldRelativeImmersion FiniteNativePatchFamily

/-- A compact separated boundary/source residual stays coincidence-free near
zero. Near-diagonal control is then supplied by the SAME parameter family. -/
theorem boundary_clean_common_ball
    {P X : Type*} [NormedAddCommGroup P]
    [TopologicalSpace X] [T2Space X]
    (f : P → ℂ → X) (A S : Set ℂ) (hA : IsCompact A) (hS : IsCompact S)
    (hAS : A ⊆ S)
    (hf : ∀ z ∈ S, ContinuousAt (uncurry f) (0,z))
    (hclean : ∀ x ∈ A, ∀ y ∈ S, f 0 x = f 0 y → x = y)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (hsep : ∀ v : P, ‖v‖ < η → ∀ x ∈ S, ∀ y ∈ S,
      dist x y < ε → f v x = f v y → x = y) :
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧
      ∀ v : P, ‖v‖ < η' → ∀ x ∈ A, ∀ y ∈ S,
        f v x = f v y → x = y := by
  let K : Set (ℂ × ℂ) := (A ×ˢ S) ∩ {q | ε ≤ dist q.1 q.2}
  have hK : IsCompact K := (hA.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let G : P × (ℂ × ℂ) → X × X := fun p => (f p.1 p.2.1,f p.1 p.2.2)
  have hG : ∀ q ∈ K, ContinuousAt G (0,q) := by
    intro q hq
    have hL : ContinuousAt (fun p : P × (ℂ × ℂ) => (p.1,p.2.1)) (0,q) :=
      continuousAt_fst.prodMk continuousAt_snd.fst
    have hR : ContinuousAt (fun p : P × (ℂ × ℂ) => (p.1,p.2.2)) (0,q) :=
      continuousAt_fst.prodMk continuousAt_snd.snd
    exact ((hf q.1 (hAS hq.1.1)).comp_of_eq hL rfl).prodMk
      ((hf q.2 hq.1.2).comp_of_eq hR rfl)
  have hO : IsOpen {q : X × X | q.1 ≠ q.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hbase : ∀ q ∈ K, G (0,q) ∈ {q : X × X | q.1 ≠ q.2} := by
    intro q hq he
    have hxy := hclean q.1 hq.1.1 q.2 hq.1.2 he
    have hd := hq.2
    change ε ≤ dist q.1 q.2 at hd
    rw [hxy,dist_self] at hd
    exact (not_le_of_gt hε) hd
  obtain ⟨V,hVo,h0V,hV⟩ := compact_parameter_open_tube G K hK _ hO hG hbase
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds h0V)
  refine ⟨min η δ,lt_min hη hδ,min_le_left _ _,?_⟩
  intro v hv x hx y hy he
  have hvη : ‖v‖ < η := lt_of_lt_of_le hv (min_le_left _ _)
  by_cases hxy : dist x y < ε
  · exact hsep v hvη x (hAS hx) y hy hxy he
  · have hvV : v ∈ V := hδV (by
      simpa only [mem_ball,dist_zero_right] using lt_of_lt_of_le hv (min_le_right η δ))
    exact False.elim (hV v hvV (x,y) ⟨⟨hx,hy⟩,le_of_not_gt hxy⟩ he)

end Poincare4D.ActualProtectedDiskReplacement
#print axioms Poincare4D.ActualProtectedDiskReplacement.boundary_clean_common_ball
