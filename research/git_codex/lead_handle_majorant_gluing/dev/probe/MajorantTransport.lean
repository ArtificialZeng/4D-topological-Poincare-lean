import IdealHandleTargets
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology
open Poincare4D.IdealWholeModel

theorem majorant_continuous {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {q : X → Y} {A : Set X} (hq : MajorantNearHomeomorphismRel q A) : Continuous q := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨h,he,_⟩ := hq (fun _ => ε/3) continuous_const (fun _ => by positivity)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 h.continuous.continuousAt (ε/3) (by positivity)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have ht := dist_triangle4 (q y) (h y) (h x) (q x)
  have hx := he x
  have hy' := he y
  have hh := hd hy
  rw [dist_comm (h x) (q x)] at ht
  linarith

/-- Continuous fine control for postcomposition, using distance from the graph
of q to the closed set of pairs that violate the prescribed error. -/
theorem continuous_error_control {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (q : X → Y) (hq : Continuous q) (f : Y → Z) (hf : Continuous f)
    (η : X → ℝ) (hη : Continuous η) (hp : ∀ x, 0 < η x) :
    ∃ δ : X → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ∀ x y, dist (q x) y < δ x → dist (f (q x)) (f y) < η x := by
  classical
  let B : Set (X × Y) := {p | η p.1 ≤ dist (f (q p.1)) (f p.2)}
  have hB : IsClosed B := isClosed_le (hη.comp continuous_fst)
    ((hf.comp (hq.comp continuous_fst)).dist (hf.comp continuous_snd))
  rcases B.eq_empty_or_nonempty with hE | hN
  · refine ⟨fun _ => 1,continuous_const,fun _ => by norm_num,?_⟩
    intro x y _
    by_contra h
    have : (x,y) ∈ B := le_of_not_gt h
    simpa [hE] using this
  · let δ : X → ℝ := fun x => infDist (x,q x) B
    refine ⟨δ,(continuous_infDist_pt B).comp (continuous_id.prodMk hq),?_,?_⟩
    · intro x
      apply (hB.notMem_iff_infDist_pos hN).1
      change ¬ η x ≤ dist (f (q x)) (f (q x))
      simpa using not_le_of_gt (hp x)
    · intro x y hy
      by_contra h
      have hb : (x,y) ∈ B := le_of_not_gt h
      have hh := infDist_le_dist_of_mem (x := (x,q x)) hb
      have he : dist (x,q x) (x,y) = dist (q x) y := by simp [Prod.dist_eq]
      rw [he] at hh
      exact (not_lt_of_ge hh) hy

theorem majorantTransport_holds : majorantTransportTarget := by
  intro X Y X' Y' _ _ _ _ _ q hs ht A hq η hη hp
  let η₀ : X → ℝ := fun x => η (hs.symm x)
  obtain ⟨δ,hδ,hpδ,hctrl⟩ := continuous_error_control q (majorant_continuous hq)
    ht ht.continuous η₀ (hη.comp hs.symm.continuous) (fun x => hp _)
  obtain ⟨h,he,hfix⟩ := hq δ hδ hpδ
  refine ⟨(hs.trans h).trans ht,fun x => ?_,fun x hx => ?_⟩
  · have hh := hctrl (hs x) (h (hs x)) (he (hs x))
    simpa [η₀] using hh
  · change ht (h (hs x)) = ht (q (hs x))
    rw [hfix (hs x) hx]
end Poincare4D.IdealHandleModel
