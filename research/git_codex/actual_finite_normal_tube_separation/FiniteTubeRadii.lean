import FiniteCompactSeparation
import UniformNormalNeighborhood

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Classical

namespace Poincare4D.FiniteNormalTubeSeparation
open ActualNormalTubeObstacleAvoidance

/-- True simultaneous finite shrinking. Compact disjoint zero sections and
continuous ORIGINAL tube maps produce their radii and open separators.
No separation of expanded tubes or chosen radius is assumed. -/
theorem exists_finite_separated_tube_radii
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (E S : ι → Type*) [∀i, NormedAddCommGroup (E i)]
    [∀i, TopologicalSpace (S i)] [∀i, CompactSpace (S i)]
    (r : ι → ℝ) (hr : ∀i, 0<r i)
    (T : ∀i, ({x : E i // ‖x‖<r i} × S i) → X)
    (hT : ∀i, Continuous (T i))
    (hpair : Pairwise (fun i j => Disjoint
      (range (fun s => T i (⟨0,by simpa using hr i⟩,s)))
      (range (fun s => T j (⟨0,by simpa using hr j⟩,s)))))
    (K : Set X) (hK : IsClosed K)
    (hzero : ∀i s, T i (⟨0,by simpa using hr i⟩,s)∉K) :
    ∃epsilon : ι → ℝ, (∀i, 0<epsilon i ∧ epsilon i≤r i) ∧
      (∀i (x : {x : E i // ‖x‖<r i}), ‖x.val‖≤epsilon i →
        ∀s : S i, T i (x,s)∉K) ∧
      ∀i j, i≠j → ∀x : {x : E i // ‖x‖<r i}, ‖x.val‖≤epsilon i →
        ∀y : {y : E j // ‖y‖<r j}, ‖y.val‖≤epsilon j →
        ∀s : S i, ∀t : S j, T i (x,s)≠T j (y,t) := by
  let C (i : ι) : Set X := range (fun s : S i => T i (⟨0,by simpa using hr i⟩,s))
  have hc (i : ι) : IsCompact (C i) :=
    isCompact_range ((hT i).comp (continuous_const.prodMk continuous_id))
  obtain ⟨O,hO,hdisj⟩ := exists_pairwise_disjoint_open_neighborhoods C hc hpair
  let V (i : ι) := O i ∩ Kᶜ
  have hv (i : ι) : IsOpen (V i) := (hO i).1.inter hK.isOpen_compl
  have hz (i : ι) (s : S i) : T i (⟨0,by simpa using hr i⟩,s)∈V i :=
    ⟨(hO i).2 ⟨s,rfl⟩,hzero i s⟩
  have hh (i : ι) := exists_uniform_normal_radius (hr i) (T i) (hT i)
    (V i)ᶜ (hv i).isClosed_compl (fun s => not_not.mpr (hz i s))
  choose epsilon hepos hele he using hh
  have hin (i : ι) (x : {x : E i // ‖x‖<r i}) (hx : ‖x.val‖≤epsilon i) (s : S i) :
      T i (x,s)∈V i := not_not.mp (he i x hx s)
  refine ⟨epsilon,fun i=>⟨hepos i,hele i⟩,?_,?_⟩
  · intro i x hx s
    exact (hin i x hx s).2
  · intro i j hij x hx y hy s t hxy
    apply disjoint_left.mp (hdisj hij) (hin i x hx s).1
    rw [hxy]
    exact (hin j y hy t).1

end Poincare4D.FiniteNormalTubeSeparation
