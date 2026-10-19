import DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies
import DifferentialGeometry.Topology.Schoenflies.OpenEmbeddingCollapse
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
Finite base cases of Freedman's sphere shrinking theorem. This file does not
formalize a Casson handle or assert that a finite base case proves the benchmark.
-/

namespace Poincare4D

open Set Metric _root_.Topology
open DifferentialGeometry.Topology

/-- Uniform approximation by actual homeomorphisms, with the standard metric. -/
def NearHomeomorphism {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : X ≃ₜ Y, ∀ x, dist (f x) (e x) < ε

/-- A cellular single-fiber quotient of a compact metric space is uniformly
approximable by homeomorphisms. The cellularity is an explicit input here. -/
theorem nearHomeomorphism_of_cellular_single_fiber
    {n : ℕ} {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} {K : Set X} (hf : Continuous f) (hfs : Function.Surjective f)
    (hfK : collapsesExactly f K) (hK : isCellular n K) (hne : K.Nonempty) :
    NearHomeomorphism f := by
  intro ε hε
  obtain ⟨k, hk⟩ := hne
  let p := f k
  let T : Set Y := (ball p (ε / 2))ᶜ
  have hT : IsClosed T := isOpen_ball.isClosed_compl
  have hdisj : Disjoint K (f ⁻¹' T) := by
    apply disjoint_left.mpr
    intro x hx hxT
    have hxp : f x = p := (hfK x k).mpr (Or.inr ⟨hx, hk⟩)
    exact hxT (hxp ▸ mem_ball_self (by positivity))
  obtain ⟨e, hefix, hepre⟩ := hK.exists_homeomorph_preserving_preimage
    hf hfs hfK hT hdisj
  refine ⟨e, ?_⟩
  intro x
  by_cases hfx : f x ∈ T
  · rw [hefix x hfx, dist_self]
    exact hε
  · have hfxball : f x ∈ ball p (ε / 2) := not_not.mp hfx
    have hexball : e x ∈ ball p (ε / 2) := by
      by_contra hex
      have hxT : x ∈ e ⁻¹' T := hex
      rw [hepre] at hxT
      exact hfx hxT
    calc
      dist (f x) (e x) ≤ dist (f x) p + dist p (e x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.mp hfxball)
        (by simpa only [dist_comm] using mem_ball.mp hexball)
      _ = ε := by ring

/-- A continuous sphere surjection with a single nontrivial fiber has cellular
fiber. Unlike the preceding general lemma, cellularity is proved here. -/
theorem isCellular_of_sphere_single_fiber
    {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hf : Continuous f) (hfs : Function.Surjective f)
    (hfK : collapsesExactly f K) (hK : IsCompact K)
    (hne : K.Nonempty) (hproper : K ≠ univ) : isCellular n K := by
  classical
  obtain ⟨q, hq⟩ := nonempty_compl.mpr hproper
  let e := sphereComplSingletonHomeomorph q
  let φ := Subtype.val ∘ e.symm
  have hφ : IsOpenEmbedding φ :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hrange : range φ = {q}ᶜ := by
    change range (Subtype.val ∘ e.symm) = {q}ᶜ
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hKφ : K ⊆ range φ := by
    rw [hrange]
    intro x hx heq
    exact hq (heq ▸ hx)
  obtain ⟨c, hKc, hcφ⟩ := exists_embeddedClosedCell_in_openEmbedding hφ hK hKφ
  let K' := c.map ⁻¹' K
  let F := f ∘ c.map
  have hF : Continuous F := hf.comp c.isClosedEmbedding.continuous
  have hFK : collapsesExactly F K' := by
    intro x y
    simpa only [F, K', Function.comp_apply, mem_preimage,
      c.isClosedEmbedding.injective.eq_iff] using hfK (c.map x) (c.map y)
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK' : IsCompact K' := (hK.isClosed.preimage c.isClosedEmbedding.continuous).isCompact
  have hK'ne : K'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := c.interiorSet_subset_carrier (hKc hx)
    refine ⟨y, ?_⟩
    change c.map y ∈ K
    rwa [hy]
  have hK'I : K' ⊆ diskInterior n := by
    intro x hx
    exact c.isClosedEmbedding.injective.mem_set_image.mp (hKc hx)
  have hFproper : range F ≠ univ := by
    intro hall
    obtain ⟨y, hy⟩ : f q ∈ range F := hall ▸ mem_univ _
    rcases (hfK (c.map y) q).mp hy with heq | ⟨_, hqK⟩
    · have hqφ := hcφ (mem_range_self y)
      rw [heq, hrange] at hqφ
      exact hqφ rfl
    · exact hq hqK
  have hFI : IsOpen (F '' diskInterior n) := by
    change IsOpen ((f ∘ c.map) '' diskInterior n)
    rw [image_comp]
    apply isOpen_image_of_saturated hf c.isOpen_interior isOpen_univ (subset_univ _)
      (by rw [hfs.range_eq])
    intro x y hxy hx
    rcases (hfK x y).mp hxy with rfl | ⟨_, hy⟩
    · exact hx
    · exact hKc hy
  have hcell := c.isCellular_image_of_collapsesExactly_sphere
    hF hFK hK' hK'ne hK'I hFproper hFI
  have hKimage : c.map '' K' = K :=
    image_preimage_eq_of_subset (hKc.trans c.interiorSet_subset_carrier)
  rwa [hKimage] at hcell

/-- The one-singular-fiber base case of finite sphere shrinking. -/
theorem nearHomeomorphism_of_sphere_single_fiber
    {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hf : Continuous f) (hfs : Function.Surjective f)
    (hfK : collapsesExactly f K) (hK : IsCompact K)
    (hne : K.Nonempty) (hproper : K ≠ univ) : NearHomeomorphism f :=
  nearHomeomorphism_of_cellular_single_fiber hf hfs hfK
    (isCellular_of_sphere_single_fiber hf hfs hfK hK hne hproper) hne

/-- Singular values are values having at least two distinct preimages. -/
def SingularValues {X Y : Type*} (f : X → Y) : Set Y :=
  {y | ∃ x x', x ≠ x' ∧ f x = y ∧ f x' = y}

private theorem exists_openEmbedding_euclidean_in_open
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (p : M) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding φ ∧
      φ 0 = p ∧ range φ ⊆ U := by
  let c := (chartAt (EuclideanSpace ℝ (Fin n)) p).restr U
  have hp : p ∈ c.source := by
    rw [OpenPartialHomeomorph.restr_source' _ U hU]
    exact ⟨mem_chart_source _ p, hpU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hp)
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) := OpenPartialHomeomorph.univBall (c p) r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  let ψ := u.trans c.symm
  have hsource : ψ.source = univ := by
    ext v
    simp only [ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff, hus,
      mem_univ, true_and, mem_preimage, iff_true]
    exact hball (hut ▸ u.map_source (hus ▸ mem_univ v))
  refine ⟨ψ, ψ.isOpenEmbedding hsource, ?_, ?_⟩
  · change c.symm (OpenPartialHomeomorph.univBall (c p) r 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact c.left_inv hp
  · rintro _ ⟨v, rfl⟩
    have hmem : ψ v ∈ c.source :=
      c.symm.map_source (hball (hut ▸ u.map_source (hus ▸ mem_univ v)))
    rw [OpenPartialHomeomorph.restr_source' _ U hU] at hmem
    exact hmem.2

/-- Finite singular values force each fiber of a sphere self-surjection to be
cellular. This is a finite base case and does not assume a shrinking theorem. -/
theorem isCellular_fiber_of_finite_singularValues
    {f : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hf : Continuous f) (hfs : Function.Surjective f)
    (hfinite : (SingularValues f).Finite)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    isCellular 4 (f ⁻¹' {p}) := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  let E := EuclideanSpace ℝ (Fin 4)
  let U : Set S := (SingularValues f \ {p})ᶜ
  have hU : IsOpen U := (hfinite.subset (sdiff_subset : SingularValues f \ {p} ⊆ SingularValues f)).isClosed.isOpen_compl
  have hpU : p ∈ U := by simp [U]
  obtain ⟨φ, hφ, hφ0, hφU⟩ := exists_openEmbedding_euclidean_in_open (n := 4) p hU hpU
  have hpφ : p ∈ range φ := ⟨0, hφ0⟩
  have hproperφ : range φ ≠ univ := by
    intro heq
    apply noncompact_univ E
    apply hφ.isEmbedding.isCompact_iff.mpr
    rw [image_univ, heq]
    exact isCompact_univ
  obtain ⟨q, hqs, hqK, _, _⟩ := exists_collapse_of_openEmbedding hφ hproperφ
  let H : OnePoint E ≃ₜ S := onePointEquivSphereOfFinrankEq (by simp [E])
  let G : S → S := H ∘ q ∘ f
  let A : Set S := f ⁻¹' (range φ)ᶜ
  let B : Set S := f ⁻¹' {p}
  have hG : Continuous G := H.continuous.comp (q.continuous.comp hf)
  have hGs : Function.Surjective G := H.surjective.comp (hqs.comp hfs)
  have hGB : ∀ x y, G x = G y ↔ x = y ∨
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
    intro x y
    change H (q (f x)) = H (q (f y)) ↔ _
    rw [H.injective.eq_iff, hqK (f x) (f y)]
    constructor
    · rintro (hxy | hxy)
      · by_cases heq : x = y
        · exact Or.inl heq
        · by_cases hxφ : f x ∈ range φ
          · have hbad : f x ∈ SingularValues f := ⟨x, y, heq, rfl, hxy.symm⟩
            have hxp : f x = p := by
              by_contra hne
              exact hφU hxφ ⟨hbad, hne⟩
            exact Or.inr (Or.inr ⟨hxp, hxy.symm.trans hxp⟩)
          · refine Or.inr (Or.inl ⟨hxφ, ?_⟩)
            change f y ∉ range φ
            rwa [← hxy]
      · exact Or.inr (Or.inl hxy)
    · rintro (rfl | hxy | hxy)
      · exact Or.inl rfl
      · exact Or.inr hxy
      · exact Or.inl (hxy.1.trans hxy.2.symm)
  have hA : IsCompact A := (hφ.isOpen_range.isClosed_compl.preimage hf).isCompact
  have hB : IsCompact B := (isClosed_singleton.preimage hf).isCompact
  have hAne : A.Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_compl.mpr hproperφ
    obtain ⟨x, rfl⟩ := hfs z
    exact ⟨x, hz⟩
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hfs p
    exact ⟨x, hx⟩
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact hxA (hxB ▸ hpφ)
  have hABproper : A ∪ B ≠ univ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨x, hx⟩ := hfs (φ v)
    have hxA : x ∉ A := by
      change ¬ f x ∉ range φ
      exact not_not.mpr (hx ▸ mem_range_self v)
    have hxB : x ∉ B := by
      intro hxp
      have hv0 : φ v = φ 0 := hx.symm.trans (hxp.trans hφ0.symm)
      exact hv (hφ.injective hv0)
    intro hall
    have hxAB : x ∈ A ∪ B := hall ▸ mem_univ x
    exact hxAB.elim hxA hxB
  exact (isCellular_two_fibers hG hGs hGB hA hB hAne hBne hAB hABproper).2

/-- Uniform near-homeomorphisms compose when the intermediate space is compact. -/
theorem NearHomeomorphism.comp
    {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y]
    [MetricSpace Z] {f : X → Y} {g : Y → Z}
    (hg : NearHomeomorphism g) (hf : NearHomeomorphism f) :
    NearHomeomorphism (g ∘ f) := by
  intro ε hε
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (ε / 2) (by positivity)
  obtain ⟨d, hd⟩ := hf δ hδ
  refine ⟨d.trans e, ?_⟩
  intro x
  calc
    dist ((g ∘ f) x) ((d.trans e) x) ≤
        dist (g (f x)) (e (f x)) + dist (e (f x)) (e (d x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (he (f x)) (hclose (hd x))
    _ = ε := by ring

private theorem exists_factor_single_fiber
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hfs : Function.Surjective f) (p : Y)
    {q : X → X} (hq : Continuous q) (hqs : Function.Surjective q)
    (hqK : collapsesExactly q (f ⁻¹' {p})) :
    ∃ g : X → Y, Continuous g ∧ Function.Surjective g ∧ g ∘ q = f ∧
      SingularValues g ⊆ SingularValues f \ {p} := by
  classical
  have hqs' := hqs
  choose r hr using hqs
  let g := f ∘ r
  have hgq (x : X) : g (q x) = f x := by
    rcases (hqK (r (q x)) x).mp (hr (q x)) with h | h
    · exact congrArg f h
    · exact h.1.trans h.2.symm
  have hgqfun : g ∘ q = f := funext hgq
  have hg : Continuous g := (IsQuotientMap.of_surjective_continuous hqs' hq).continuous_iff.mpr
    (hgqfun ▸ hf)
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hfs y
    exact ⟨q x, (hgq x).trans hx⟩
  refine ⟨g, hg, hgs, hgqfun, ?_⟩
  rintro y ⟨a, b, hab, ha, hb⟩
  have hrab : r a ≠ r b := by
    intro heq
    apply hab
    rw [← hr a, ← hr b, heq]
  refine ⟨⟨r a, r b, hrab, ha, hb⟩, ?_⟩
  intro hyp
  have hqeq : q (r a) = q (r b) := (hqK (r a) (r b)).mpr
    (Or.inr ⟨ha.trans hyp, hb.trans hyp⟩)
  exact hab ((hr a).symm.trans (hqeq.trans (hr b)))

/-- Finite singular-value sets suffice for uniform approximation of sphere
self-surjections. The proof explicitly establishes cellularity and removes one
fiber at a time; it does not invoke Freedman's tame-zero theorem. -/
theorem nearHomeomorphism_of_finite_singularValues
    {f : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hf : Continuous f) (hfs : Function.Surjective f)
    (hfinite : (SingularValues f).Finite) : NearHomeomorphism f := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  have hmain (P : Set S) (hP : P.Finite) :
      ∀ (F : S → S), Continuous F → Function.Surjective F →
        SingularValues F ⊆ P → NearHomeomorphism F := by
    induction P, hP using Set.Finite.induction_on with
    | empty =>
      intro F hF hFs hbad
      have hinj : Function.Injective F := by
        intro x y hxy
        by_contra hne
        exact hbad ⟨x, y, hne, rfl, hxy.symm⟩
      let e := (Equiv.ofBijective F ⟨hinj, hFs⟩).toHomeomorphOfContinuousClosed hF hF.isClosedMap
      intro ε hε
      refine ⟨e, fun x => ?_⟩
      change dist (F x) (F x) < ε
      simpa only [dist_self] using hε
    | @insert p P hp hP ih =>
      intro F hF hFs hbad
      have hfinF : (SingularValues F).Finite := (hP.insert p).subset hbad
      have hcell : isCellular 4 (F ⁻¹' {p}) :=
        isCellular_fiber_of_finite_singularValues hF hFs hfinF p
      obtain ⟨q, hqs, hqK⟩ := hcell.exists_collapse
      have hne : (F ⁻¹' {p}).Nonempty := by
        obtain ⟨x, hx⟩ := hFs p
        exact ⟨x, hx⟩
      have hqnear : NearHomeomorphism q :=
        nearHomeomorphism_of_cellular_single_fiber q.continuous hqs hqK hcell hne
      obtain ⟨g, hg, hgs, hgq, hsingg⟩ :=
        exists_factor_single_fiber hF hFs p q.continuous hqs hqK
      have hgP : SingularValues g ⊆ P := by
        intro y hy
        have hys := hsingg hy
        exact (hbad hys.1).resolve_left hys.2
      have hgnear := ih g hg hgs hgP
      rw [← hgq]
      exact hgnear.comp hqnear
  exact hmain (SingularValues f) hfinite f hf hfs (subset_refl _)

end Poincare4D
