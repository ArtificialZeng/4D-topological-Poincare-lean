import RelativeMorseCorrection
import SmoothProperExhaustion

/-! A stationary compact-exhaustion construction of one GLOBAL proper
Morse function. Boundarylessness is used for this source manifold, never
for a capped cobordism. No stable sequence or final Morse map is input. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace Poincare4D.GlobalProperMorse
open DifferentialGeometry.Morse DifferentialGeometry.Topology.Morse
variable {E H : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/- Locality of the native critical/Hessian predicates. The chart derivative
argument is the one in reference Morse.Naturality, without importing that
otherwise unnecessary large branch. -/
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem morse_of_eventuallyEq {f g : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] g)
    (hm : IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x := by
  intro hc
  have hfc : IsCriticalPointAt I f x := heq.mfderiv_eq.trans hc
  have hn := (hm hfc).2
  have hx := mem_extChartAt_source (I := I) x
  have hxt := (extChartAt I x).map_source hx
  have hs : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds hxt)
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

private def Good (K : CompactExhaustion M) (n : ℕ) (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧ IsProperMap f ∧
    ∀x∈K n,IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x

private theorem exists_next (K : CompactExhaustion M) (n : ℕ) (f : M → ℝ)
    (hf : Good (I := I) K n f) :
    ∃g : M → ℝ,Good (I := I) K (n+1) g ∧ EqOn g f (K n) ∧
      ∀x,dist (g x) (f x)<(1/2:ℝ)^(n+2) := by
  obtain ⟨g,hg,hp,hclose,_,_,⟨N,hN,hKN,heq⟩,hm,_⟩ :=
    exists_proper_relative_morse_correction hf.1 hf.2.1 continuous_const
      (fun _ => pow_pos (by norm_num : (0:ℝ)<1/2) _) (K.isCompact (n+1))
      (K.isCompact n).isClosed.isOpen_compl (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun x _ hx => hf.2.2 x (not_not.mp hx))
  refine ⟨g,⟨hg,hp,hm⟩,?_,fun x => (hclose x).trans_le (min_le_left _ _)⟩
  intro x hx
  exact heq (hKN (by simpa only [compl_compl] using hx))

/-- Given any global smooth proper seed, construct a SINGLE global smooth
proper Morse function within uniform distance one. Every point is eventually
fixed on an open neighborhood in the constructed exhaustion sequence. -/
theorem exists_global_proper_morse_near [SigmaCompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hp : IsProperMap f) :
    ∃g : M → ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
      (∀x,dist (g x) (f x)<1) ∧
      ∀x,IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  have h0 : Good (I := I) K 0 f := by
    refine ⟨hf,hp,?_⟩
    intro x hx
    have hx' : x∈(∅ : Set M) := hx
    exact hx'.elim
  let next : ∀n, {g : M → ℝ // Good (I := I) K n g} →
      {g : M → ℝ // Good (I := I) K (n+1) g} := fun n g =>
    ⟨(exists_next K n g.val g.property).choose,(exists_next K n g.val g.property).choose_spec.1⟩
  let seq : ∀n,{g : M → ℝ // Good (I := I) K n g} := Nat.rec ⟨f,h0⟩ next
  let F : ℕ → M → ℝ := fun n => (seq n).val
  have hgood (n : ℕ) : Good (I := I) K n (F n) := (seq n).property
  have hstep (n : ℕ) : EqOn (F (n+1)) (F n) (K n) ∧
      ∀x,dist (F (n+1) x) (F n x)<(1/2:ℝ)^(n+2) := by
    exact (exists_next K n (seq n).val (seq n).property).choose_spec.2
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
  have hm (x : M) : IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x := by
    obtain ⟨n,hn⟩ := K.exists_mem_nhds x
    exact morse_of_eventuallyEq ((hagree n).eventuallyEq_of_mem hn).symm
      ((hgood n).2.2 x (mem_of_mem_nhds hn))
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
    (hbound (K.find x) x).trans_lt (by have h := pow_pos (by norm_num : (0:ℝ)<1/2) (K.find x+1);linarith)
  have hproper : IsProperMap g := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hg.continuous,fun L hL => ?_⟩
    obtain ⟨r,hr⟩ := hL.isBounded.subset_closedBall (0:ℝ)
    apply (hp.isCompact_preimage (isCompact_closedBall (0:ℝ) (1+r))).of_isClosed_subset
      (hL.isClosed.preimage hg.continuous)
    intro x hx
    have hfg : dist (f x) (g x)≤1 := by rw [dist_comm];exact (hclose x).le
    exact (dist_triangle (f x) (g x) 0).trans (add_le_add hfg (hr hx))
  exact ⟨g,hg,hproper,hclose,hm⟩

/-- A global nonnegative smooth proper Morse function on every finite-
dimensional real Hausdorff sigma-compact boundaryless smooth manifold.
The proper seed and compact exhaustion are produced, not assumed. -/
theorem exists_nonnegative_global_proper_morse [SigmaCompactSpace M] :
    ∃g : M → ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ (∀x,0≤g x) ∧ IsProperMap g ∧
      (∀x,IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x) ∧
      ∀a : ℝ,IsCompact {x | g x≤a} := by
  obtain ⟨f,hf,hn,hp,_⟩ := ProperSmoothExhaustion.exists_nonnegative_smooth_proper I (M := M)
  have hf1 : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => f x+1) := hf.add contMDiff_const
  have hp1 : IsProperMap (fun x => f x+1) :=
    (Homeomorph.addRight (1:ℝ)).isProperMap.comp hp
  obtain ⟨g,hg,hpg,hclose,hm⟩ := exists_global_proper_morse_near hf1 hp1
  have hnonneg (x : M) : 0≤g x := by
    have hc := hclose x
    rw [Real.dist_eq] at hc
    have hh := (abs_lt.mp hc).1
    linarith [hn x]
  refine ⟨g,hg,hnonneg,hpg,hm,?_⟩
  intro a
  have he : {x | g x≤a}=g ⁻¹' Icc 0 a := by
    ext x
    exact ⟨fun h => ⟨hnonneg x,h⟩,And.right⟩
  rw [he]
  exact hpg.isCompact_preimage isCompact_Icc

end Poincare4D.GlobalProperMorse
