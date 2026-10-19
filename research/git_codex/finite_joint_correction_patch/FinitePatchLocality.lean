import FiniteJointPatch

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.FiniteJointCorrectionPatch
open DifferentialGeometry.Topology.Morse

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

/-- The selected profile is the exact local sum, uniformly in the entire
comparison parameter. No claim that every point of an arbitrary V_i avoids
other supports is made. -/
theorem patch_eventually_selected_uniform (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (i : ι) (x : X) (hothers : ∀j,j≠i→x∉K j) :
    ∀ᶠ y in 𝓝 x, ∀s : ℝ, patch g C (y,s)=g y+C i (y,s) := by
  have heach (j : ι) : ∀ᶠ y in 𝓝 x,j≠i→∀s : ℝ,C j (y,s)=0 := by
    by_cases hji : j=i
    · exact Filter.Eventually.of_forall (fun _ hn => (hn hji).elim)
    · exact (eventually_zero_uniform_parameter (C j) (K j) (hK j) (hzero j)
        (hothers j hji)).mono (fun y hy _ => hy)
  exact (Filter.eventually_all.mpr heach).mono (fun y hy s =>
    patch_eq_selected g C i y s (fun j hji=>hy j hji s))

theorem patch_eventually_selected_of_pairwise (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (hdisj : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (i : ι) (x : X) (hx : x∈K i) :
    ∀ᶠ y in 𝓝 x, ∀s : ℝ, patch g C (y,s)=g y+C i (y,s) := by
  apply patch_eventually_selected_uniform g C K hK hzero i x
  intro j hji hxj
  exact (Set.disjoint_left.mp (hdisj hji.symm)) hx hxj

theorem patch_eventually_baseline_uniform (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (x : X) (hx : x∉⋃i,K i) :
    ∀ᶠ y in 𝓝 x, ∀s : ℝ, patch g C (y,s)=g y := by
  filter_upwards [(isClosed_iUnion_of_finite hK).isOpen_compl.mem_nhds hx] with y hy
  exact fun s=>patch_eq_baseline_off_union g C K hzero y hy s

/-- The actual local equality can be consumed as one open spatial neighborhood,
without taking an intersection over the unbounded parameter. -/
theorem exists_open_selected_neighborhood (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (i : ι) (x : X) (hothers : ∀j,j≠i→x∉K j) :
    ∃O : Set X,IsOpen O ∧ x∈O ∧ ∀y∈O,∀s : ℝ,patch g C (y,s)=g y+C i (y,s) := by
  obtain ⟨O,hOsub,hO,hxO⟩ := mem_nhds_iff.mp
    (patch_eventually_selected_uniform g C K hK hzero i x hothers)
  exact ⟨O,hO,hxO,fun y hy=>hOsub hy⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H X] (I : ModelWithCorners ℝ E H)

theorem patch_mfderiv_eq_selected (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (i : ι) (x : X) (hothers : ∀j,j≠i→x∉K j) (s : ℝ) :
    mfderiv I 𝓘(ℝ,ℝ) (fun y=>patch g C (y,s)) x=
      mfderiv I 𝓘(ℝ,ℝ) (fun y=>g y+C i (y,s)) x := by
  have heq : (fun y=>patch g C (y,s)) =ᶠ[𝓝 x] (fun y=>g y+C i (y,s)) :=
    (patch_eventually_selected_uniform g C K hK hzero i x hothers).mono (fun _ hy=>hy s)
  exact heq.mfderiv_eq

theorem patch_noncritical_of_selected (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (i : ι) (x : X) (hothers : ∀j,j≠i→x∉K j) (s : ℝ)
    (hreg : ¬IsCriticalPointAt I (fun y=>g y+C i (y,s)) x) :
    ¬IsCriticalPointAt I (fun y=>patch g C (y,s)) x := by
  change mfderiv I 𝓘(ℝ,ℝ) (fun y=>patch g C (y,s)) x≠0
  rw [patch_mfderiv_eq_selected I g C K hK hzero i x hothers s]
  exact hreg

theorem patch_noncritical_on_disjoint_support (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (hdisj : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (i : ι) (x : X) (hx : x∈K i) (s : ℝ)
    (hreg : ¬IsCriticalPointAt I (fun y=>g y+C i (y,s)) x) :
    ¬IsCriticalPointAt I (fun y=>patch g C (y,s)) x := by
  apply patch_noncritical_of_selected I g C K hK hzero i x _ s hreg
  intro j hji hxj
  exact (Set.disjoint_left.mp (hdisj hji.symm)) hx hxj

theorem patch_mfderiv_eq_baseline (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (x : X) (hx : x∉⋃i,K i) (s : ℝ) :
    mfderiv I 𝓘(ℝ,ℝ) (fun y=>patch g C (y,s)) x=mfderiv I 𝓘(ℝ,ℝ) g x := by
  have heq : (fun y=>patch g C (y,s)) =ᶠ[𝓝 x] g :=
    (patch_eventually_baseline_uniform g C K hK hzero x hx).mono (fun _ hy=>hy s)
  exact heq.mfderiv_eq

theorem patch_noncritical_off_support (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (x : X) (hx : x∉⋃i,K i) (s : ℝ) (hreg : ¬IsCriticalPointAt I g x) :
    ¬IsCriticalPointAt I (fun y=>patch g C (y,s)) x := by
  change mfderiv I 𝓘(ℝ,ℝ) (fun y=>patch g C (y,s)) x≠0
  rw [patch_mfderiv_eq_baseline I g C K hK hzero x hx s]
  exact hreg

end Poincare4D.FiniteJointCorrectionPatch
