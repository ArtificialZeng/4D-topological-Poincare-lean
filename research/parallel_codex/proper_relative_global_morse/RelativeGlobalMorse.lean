import RelativeMorseCorrection

/-! Global relative Morse approximation on a manifold with corners.
The seed is already Morse near the boundary; the actual compact-exhaustion
construction preserves its germ on the protected closed boundary neighborhood.
No boundaryless assumption and no preconstructed correction sequence are used.
The stationary-limit argument follows GlobalProperMorse, with compact
correction sets cut away from the protected boundary neighborhood. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace Poincare4D.RelativeGlobalMorse
open DifferentialGeometry.Morse DifferentialGeometry.Topology.Morse
open Poincare4D.GlobalProperMorse
variable {E H : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem morse_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hxI : I.IsInteriorPoint x) (heq : f =ᶠ[𝓝 x] g)
    (hm : IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x := by
  intro hc
  have hfc : IsCriticalPointAt I f x := heq.mfderiv_eq.trans hc
  have hn := (hm hfc).2
  have hx := mem_extChartAt_source (I := I) x
  have hs : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x).continuousAt
      (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hxI))
  have he : (fun y => f ((extChartAt I x).symm y)) =ᶠ[𝓝 (extChartAt I x x)]
      (fun y => g ((extChartAt I x).symm y)) := by
    have hh : f =ᶠ[𝓝 ((extChartAt I x).symm (extChartAt I x x))] g := by
      simpa only [(extChartAt I x).left_inv hx] using heq
    exact hh.comp_tendsto hs
  have hQ : chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)=
      chartHessianAt (fun y => g ((extChartAt I x).symm y)) (extChartAt I x x) := by
    ext v
    change fderiv ℝ (fderiv ℝ (fun y => f ((extChartAt I x).symm y))) (extChartAt I x x) v v=
      fderiv ℝ (fderiv ℝ (fun y => g ((extChartAt I x).symm y))) (extChartAt I x x) v v
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact ⟨hc,by rwa [←hQ]⟩

private def Good (K : CompactExhaustion M) (C : Set M) (seed : M → ℝ)
    (n : ℕ) (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧ IsProperMap f ∧
    (∀x∈K n,I.IsInteriorPoint x → IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) ∧
    ∀x∈C,f =ᶠ[𝓝 x] seed

private theorem exists_next (K : CompactExhaustion M) (C : Set M) (hC : IsClosed C)
    (hboundary : ∀x,¬I.IsInteriorPoint x → x∈interior C) (seed : M → ℝ)
    (hseed : ∀x∈C,I.IsInteriorPoint x →
      IsCriticalPointAt I seed x → IsNondegenerateCriticalPointAt I seed x)
    (n : ℕ) (f : M → ℝ) (hf : Good (I := I) K C seed n f) :
    ∃g : M → ℝ,Good (I := I) K C seed (n+1) g ∧ EqOn g f (K n) ∧
      ∀x,dist (g x) (f x)<(1/2:ℝ)^(n+2) := by
  have hKI : ∀x∈K (n+1) \ interior C,I.IsInteriorPoint x := by
    intro x hx
    by_contra hn
    exact hx.2 (hboundary x hn)
  obtain ⟨g,hg,hp,hclose,_,_,⟨N,hN,hCN,heq⟩,hm,_⟩ :=
    exists_proper_relative_morse_correction hf.1 hf.2.1 continuous_const
      (fun _ => pow_pos (by norm_num : (0:ℝ)<1/2) _)
      ((K.isCompact (n+1)).inter_right isOpen_interior.isClosed_compl)
      ((K.isCompact n).isClosed.union hC).isOpen_compl hKI (by
        intro x hx hxU
        have hxKC : x∈K n ∪ C := not_not.mp hxU
        rcases hxKC with hxK | hxC
        · exact hf.2.2.1 x hxK (hKI x hx)
        · exact morse_of_eventuallyEq (hKI x hx) (hf.2.2.2 x hxC).symm
            (hseed x hxC (hKI x hx)))
  have hNmem {x : M} (hx : x∈K n ∪ C) : x∈N :=
    hCN (by simpa only [compl_compl] using hx)
  have hfixed (x : M) (hx : x∈C) : g =ᶠ[𝓝 x] seed :=
    (heq.eventuallyEq_of_mem (hN.mem_nhds (hNmem (Or.inr hx)))).trans (hf.2.2.2 x hx)
  refine ⟨g,⟨hg,hp,?_,hfixed⟩,?_,fun x => (hclose x).trans_le (min_le_left _ _)⟩
  · intro x hx hxI
    by_cases hxC : x∈interior C
    · exact morse_of_eventuallyEq hxI (hfixed x (interior_subset hxC)).symm
        (hseed x (interior_subset hxC) hxI)
    · exact hm x ⟨hx,hxC⟩
  · intro x hx
    exact heq (hNmem (Or.inl hx))

/-- A genuine global relative construction. The only initial Morse assumption
is on a closed neighborhood of the boundary. The resulting map is Morse at
EVERY interior point and agrees with the seed on a neighborhood of each
protected point, including the complete boundary. -/
theorem exists_global_relative_proper_morse [SigmaCompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hp : IsProperMap f) {C : Set M} (hC : IsClosed C)
    (hboundary : ∀x,¬I.IsInteriorPoint x → x∈interior C)
    (hMorse : ∀x∈C,I.IsInteriorPoint x →
      IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∃g : M → ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
      (∀x,dist (g x) (f x)<1) ∧
      (∀x,I.IsInteriorPoint x → IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x) ∧
      ∀x∈C,g =ᶠ[𝓝 x] f := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  have h0 : Good (I := I) K C f 0 f := by
    refine ⟨hf,hp,?_,fun _ _ => Filter.EventuallyEq.rfl⟩
    intro x hx
    have hx' : x∈(∅ : Set M) := hx
    exact hx'.elim
  let next : ∀n, {g : M → ℝ // Good (I := I) K C f n g} →
      {g : M → ℝ // Good (I := I) K C f (n+1) g} := fun n g =>
    ⟨(exists_next K C hC hboundary f hMorse n g.val g.property).choose,
      (exists_next K C hC hboundary f hMorse n g.val g.property).choose_spec.1⟩
  let seq : ∀n,{g : M → ℝ // Good (I := I) K C f n g} := Nat.rec ⟨f,h0⟩ next
  let F : ℕ → M → ℝ := fun n => (seq n).val
  have hgood (n : ℕ) : Good (I := I) K C f n (F n) := (seq n).property
  have hstep (n : ℕ) : EqOn (F (n+1)) (F n) (K n) ∧
      ∀x,dist (F (n+1) x) (F n x)<(1/2:ℝ)^(n+2) := by
    exact (exists_next K C hC hboundary f hMorse n (seq n).val (seq n).property).choose_spec.2
  have hstable (n m : ℕ) (hnm : n≤m) : EqOn (F m) (F n) (K n) := by
    induction m,hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro x hx
      exact ((hstep m).1 (K.subset hnm hx)).trans (ih hx)
  let g : M → ℝ := fun x => F (K.find x) x
  have hagree (n : ℕ) : EqOn g (F n) (K n) := by
    intro x hx
    exact (hstable (K.find x) n (K.mem_iff_find_le.mp hx) (K.mem_find x)).symm
  have hlocal (x : M) : ∃n,g =ᶠ[𝓝 x] F n := by
    obtain ⟨n,hn⟩ := K.exists_mem_nhds x
    exact ⟨n,(hagree n).eventuallyEq_of_mem hn⟩
  have hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := by
    intro x
    obtain ⟨n,hn⟩ := hlocal x
    exact (hgood n).1.contMDiffAt.congr_of_eventuallyEq hn
  have hm (x : M) (hxI : I.IsInteriorPoint x) :
      IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x := by
    obtain ⟨n,hn⟩ := K.exists_mem_nhds x
    exact morse_of_eventuallyEq hxI ((hagree n).eventuallyEq_of_mem hn).symm
      ((hgood n).2.2.1 x (mem_of_mem_nhds hn) hxI)
  have hfixed (x : M) (hx : x∈C) : g =ᶠ[𝓝 x] f := by
    obtain ⟨n,hn⟩ := hlocal x
    exact hn.trans ((hgood n).2.2.2 x hx)
  have hbound (n : ℕ) (x : M) : dist (F n x) (f x)≤1/2-(1/2:ℝ)^(n+1) := by
    induction n with
    | zero => change dist (f x) (f x)≤_;norm_num
    | succ n ih =>
      have ht := dist_triangle (F (n+1) x) (F n x) (f x)
      have hs := (hstep n).2 x
      have he : (1/2:ℝ)^(n+2)=(1/2:ℝ)^(n+1)/2 := by
        rw [show n+2=(n+1)+1 by omega,pow_succ]
        ring
      rw [he] at hs ⊢
      linarith
  have hclose (x : M) : dist (g x) (f x)<1 :=
    (hbound (K.find x) x).trans_lt (by
      have h := pow_pos (by norm_num : (0:ℝ)<1/2) (K.find x+1);linarith)
  have hproper : IsProperMap g := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hg.continuous,fun L hL => ?_⟩
    obtain ⟨r,hr⟩ := hL.isBounded.subset_closedBall (0:ℝ)
    apply (hp.isCompact_preimage (isCompact_closedBall (0:ℝ) (1+r))).of_isClosed_subset
      (hL.isClosed.preimage hg.continuous)
    intro x hx
    have hfg : dist (f x) (g x)≤1 := by rw [dist_comm];exact (hclose x).le
    exact (dist_triangle (f x) (g x) 0).trans (add_le_add hfg (hr hx))
  exact ⟨g,hg,hproper,hclose,hm,hfixed⟩

/-- Consume an actual Morse seed on an open neighborhood of the whole
boundary. The protected closed neighborhood is constructed by normality,
and the output keeps the seed on an open neighborhood of that boundary. -/
theorem exists_global_proper_morse_preserving_boundary [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hp : IsProperMap f)
    {N : Set M} (hN : IsOpen N) (hboundary : I.boundary M ⊆ N)
    (hMorse : ∀x∈N,I.IsInteriorPoint x →
      IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∃g : M → ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
      (∀x,dist (g x) (f x)<1) ∧
      (∀x,I.IsInteriorPoint x → IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x) ∧
      ∃O : Set M,IsOpen O ∧ I.boundary M ⊆ O ∧ EqOn g f O := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨O,hO,hBO,hON⟩ := normal_exists_closure_subset
    (I.isClosed_boundary (M := M) (n := ∞) (by simp)) hN hboundary
  obtain ⟨g,hg,hp,hclose,hm,hfixed⟩ := exists_global_relative_proper_morse hf hp
    (C := closure O) isClosed_closure (by
      intro x hx
      have hxB : x∈I.boundary M := (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr hx
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hO.mem_nhds (hBO hxB)) subset_closure))
    (fun x hx => hMorse x (hON hx))
  exact ⟨g,hg,hp,hclose,hm,O,hO,hBO,fun x hx =>
    (hfixed x (subset_closure hx)).self_of_nhds⟩

end Poincare4D.RelativeGlobalMorse

