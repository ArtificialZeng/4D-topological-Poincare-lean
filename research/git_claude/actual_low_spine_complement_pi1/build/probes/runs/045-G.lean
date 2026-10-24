import CollarInjTarget
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

/-! **Leaf A** (`gridPushoffTarget`): generic grid pasting of a homotopy off a closed set.

Let `H` be a homotopy in `B` between two paths of `B − C`.
1. Lebesgue subdivision. Every grid cell maps into one cover set: either `Cᶜ`, or a `LoopDead` neighbourhood of a
   point of `C`.
2. Grid vertices. A vertex is pushed off `C` by a whisker inside the intersection of the sets of its cells.
3. Grid edges. An edge that meets `C` is replaced by a pushoff (`path_pushoff_of_flat` in the open subspace given by
   the intersection of the sets of its cells). An edge off `C` is kept literally.
4. Cell commutation in `Z`. A cell with set `Cᶜ` commutes through the actual square (`square_boundary_homotopic`);
   any other cell commutes by `LoopDead`.
5. Pasting. The cells paste row by row (`ladder`). The boundary rows are the two given paths, and the boundary
   columns are constant. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric unitInterval
open DifferentialGeometry.Topology.VanKampen (standardTime standardTime_zero standardTime_last
  standardTime_castSucc_le_succ)

section Generic
variable {X : Type*} [TopologicalSpace X]

theorem homotopic_assoc {a b c d : X} (p : Path a b) (q : Path b c) (r : Path c d) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) := ⟨Path.Homotopy.transAssoc p q r⟩

/-- **Ladder lemma.** A row of commuting squares commutes. -/
theorem ladder : ∀ (m : ℕ) (pa pb : Fin (m + 1) → X)
    (Fa : (k : Fin m) → Path (pa k.castSucc) (pa k.succ)) (Fb : (k : Fin m) → Path (pb k.castSucc) (pb k.succ))
    (G : (k : Fin (m + 1)) → Path (pa k) (pb k)),
    (∀ k : Fin m, ((Fa k).trans (G k.succ)).Homotopic ((G k.castSucc).trans (Fb k))) →
    ((Path.concat pa Fa).trans (G (Fin.last m))).Homotopic ((G 0).trans (Path.concat pb Fb))
  | 0, pa, pb, Fa, Fb, G, _ => by
    rw [Path.concat_zero, Path.concat_zero]
    exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _).symm⟩
  | m + 1, pa, pb, Fa, Fb, G, h => by
    rw [Path.concat_succ, Path.concat_succ]
    have ih := ladder m (pa ∘ Fin.castSucc) (pb ∘ Fin.castSucc) (fun k => Fa k.castSucc)
      (fun k => Fb k.castSucc) (fun k => G k.castSucc) (fun k => h k.castSucc)
    exact (homotopic_assoc _ _ _).trans ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (h (Fin.last m))).trans
      ((homotopic_assoc _ _ _).symm.trans ((Path.Homotopic.hcomp ih (Path.Homotopic.refl _)).trans
        (homotopic_assoc _ _ _))))

/-- Concatenations with pointwise equal pieces agree up to the cast of their ends. -/
theorem concat_congr {m : ℕ} (pa pb : Fin (m + 1) → X) (hp : ∀ k, pa k = pb k)
    (Fa : (k : Fin m) → Path (pa k.castSucc) (pa k.succ)) (Fb : (k : Fin m) → Path (pb k.castSucc) (pb k.succ))
    (hF : ∀ k t, Fa k t = Fb k t) :
    Path.concat pa Fa = (Path.concat pb Fb).cast (hp 0) (hp (Fin.last m)) := by
  obtain rfl : pa = pb := funext hp
  obtain rfl : Fa = Fb := funext fun k => Path.ext (funext (hF k))
  rfl

theorem subpath_eq_cast {a b : X} (γ : Path a b) {t₀ t₁ : I} (h₀ : t₀ = 0) (h₁ : t₁ = 1) :
    γ.subpath t₀ t₁ = γ.cast (by rw [h₀, γ.source]) (by rw [h₁, γ.target]) := by
  subst h₀ h₁
  ext t
  simp [Path.subpath]

theorem trans_const {a b c : X} {p : Path a b} {q : Path b c} {z : X} (hp : ∀ t, p t = z)
    (hq : ∀ t, q t = z) (t : I) : (p.trans q) t = z := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem path_eq_of_const {a b : X} {p q : Path a b} {z : X} (hp : ∀ t, p t = z) (hq : ∀ t, q t = z) :
    p = q :=
  Path.ext (funext fun t => (hp t).trans (hq t).symm)

/-- A path between constant end segments is homotopic to the path it casts. -/
theorem sandwich_homotopic {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) (δ : Path a' b')
    (hδ : δ.Homotopic (γ.cast ha hb)) (c₁ : Path a a') (c₂ : Path b' b) (h₁ : ∀ t, c₁ t = a)
    (h₂ : ∀ t, c₂ t = b) : (c₁.trans (δ.trans c₂)).Homotopic γ := by
  subst ha hb
  obtain rfl : c₁ = Path.refl a' := path_eq_of_const h₁ (fun _ => rfl)
  obtain rfl : c₂ = Path.refl b' := path_eq_of_const h₂ (fun _ => rfl)
  have k1 : ((Path.refl _).trans (δ.trans (Path.refl _))).Homotopic ((Path.refl _).trans δ) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl _) ⟨Path.Homotopy.transRefl δ⟩
  have k2 : ((Path.refl _).trans δ).Homotopic δ := ⟨Path.Homotopy.reflTrans δ⟩
  exact k1.trans (k2.trans hδ)

end Generic

section Grid
variable {B : Type*} [TopologicalSpace B] {C : Set B} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flat piece inside an open set `W`, as a flat piece of the subspace `W`. -/
def FlatPiece.restrict {W : Set B} (F : FlatPiece C E) (hsub : range F.Φ ⊆ W) :
    FlatPiece (((↑) : ↥W → B) ⁻¹' C) E where
  K := F.K
  convex := F.convex
  P := F.P
  Φ := Set.codRestrict F.Φ W (fun k => hsub ⟨k, rfl⟩)
  emb := by
    refine ⟨F.emb.isEmbedding.codRestrict W _, ?_⟩
    have hr : range (Set.codRestrict F.Φ W (fun k => hsub ⟨k, rfl⟩)) = ((↑) : ↥W → B) ⁻¹' range F.Φ := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, Subtype.ext hk⟩
    rw [hr]
    exact F.emb.isOpen_range.preimage continuous_subtype_val
  core := fun k => F.core k
  conn := F.conn
  dense := F.dense

variable (hflat : ∀ x ∈ C, ∀ U : Set B, IsOpen U → x ∈ U → ∃ F : FlatPiece C E, x ∈ range F.Φ ∧ range F.Φ ⊆ U)
include hflat

/-- Pushoff of a path inside an open set. -/
theorem pushoff_within (hC : IsClosed C) {W : Set B} (hW : IsOpen W) {p q : B} (hp : p ∉ C) (hq : q ∉ C)
    (δ : Path p q) (hδ : ∀ t, δ t ∈ W) : ∃ δ' : Path p q, ∀ t, δ' t ∈ W ∧ δ' t ∉ C := by
  have hpW : p ∈ W := by have h := hδ 0; rwa [δ.source] at h
  have hqW : q ∈ W := by have h := hδ 1; rwa [δ.target] at h
  let δW : Path (⟨p, hpW⟩ : ↥W) ⟨q, hqW⟩ :=
    { toFun := fun t => ⟨δ t, hδ t⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  obtain ⟨δ', hδ', -⟩ := path_pushoff_of_flat (C := ((↑) : ↥W → B) ⁻¹' C) (E := E)
    (hC.preimage continuous_subtype_val)
    (fun x hx => by
      obtain ⟨F, ⟨k, hk⟩, hsub⟩ := hflat x.val hx W hW x.2
      exact ⟨F.restrict hsub, k, Subtype.ext hk⟩)
    (a := ⟨p, hpW⟩) (b := ⟨q, hqW⟩) hp hq δW
  exact ⟨δ'.map continuous_subtype_val, fun t => ⟨(δ' t).2, hδ' t⟩⟩

/-- A grid vertex, pushed off `C` inside an open set (literally kept when already off `C`). -/
theorem vertex_exists {W : Set B} (hW : IsOpen W) (y : B) (hy : y ∈ W) :
    ∃ (p : B) (e : Path y p), p ∉ C ∧ (∀ t, e t ∈ W) ∧ (y ∉ C → p = y) := by
  by_cases hyC : y ∈ C
  · obtain ⟨F, ⟨k, rfl⟩, -⟩ := hflat y hyC W hW hy
    obtain ⟨p, e, hp, he⟩ := F.whisker k W hW hy
    exact ⟨p, e, hp, he, fun h => (h hyC).elim⟩
  · exact ⟨y, Path.refl y, hyC, fun _ => hy, fun _ => rfl⟩

/-- A grid edge, pushed off `C` inside an open set (literally kept when already off `C`). -/
theorem edge_exists (hC : IsClosed C) {W : Set B} (hW : IsOpen W) {y y' p p' : B} (e : Path y p) (e' : Path y' p')
    (b : Path y y') (hp : p ∉ C) (hp' : p' ∉ C) (he : ∀ t, e t ∈ W) (he' : ∀ t, e' t ∈ W)
    (hb : ∀ t, b t ∈ W) (hpy : y ∉ C → p = y) (hpy' : y' ∉ C → p' = y') :
    ∃ E' : Path p p', (∀ t, E' t ∈ W ∧ E' t ∉ C) ∧ ((∀ t, b t ∉ C) → ∀ t, E' t = b t) := by
  by_cases hbC : ∀ t, b t ∉ C
  · have hy : y ∉ C := by have h := hbC 0; rwa [b.source] at h
    have hy' : y' ∉ C := by have h := hbC 1; rwa [b.target] at h
    exact ⟨b.cast (hpy hy) (hpy' hy'), fun t => ⟨hb t, hbC t⟩, fun _ _ => rfl⟩
  · obtain ⟨E', hE'⟩ := pushoff_within hflat hC hW hp hp' (e.symm.trans (b.trans e'))
      (trans_mem (symm_mem he) (trans_mem hb he'))
    exact ⟨E', hE', fun h => (hbC h).elim⟩

end Grid

/-- A path avoiding `C`, as a path of the complement. -/
def liftOff {B : Type*} [TopologicalSpace B] {C : Set B} {a b : B} (γ : Path a b) (ha : a ∉ C) (hb : b ∉ C)
    (h : ∀ t, γ t ∉ C) : Path (⟨a, ha⟩ : ↥Cᶜ) ⟨b, hb⟩ where
  toFun t := ⟨γ t, h t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

theorem mem_cell_convexComb {n : ℕ} (hn : 0 < n) (i j : Fin n) (u v : I) :
    (Set.Icc.convexComb (standardTime n i.castSucc) (standardTime n i.succ) u,
      Set.Icc.convexComb (standardTime n j.castSucc) (standardTime n j.succ) v) ∈
      Icc (standardTime n i.castSucc) (standardTime n i.succ) ×ˢ
        Icc (standardTime n j.castSucc) (standardTime n j.succ) :=
  ⟨⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn i) u,
      Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn i) u⟩,
    ⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn j) v,
      Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn j) v⟩⟩

theorem mem_Icc_convexComb {n : ℕ} (hn : 0 < n) (j : Fin n) (v : I) :
    Set.Icc.convexComb (standardTime n j.castSucc) (standardTime n j.succ) v ∈
      Icc (standardTime n j.castSucc) (standardTime n j.succ) :=
  ⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn j) v,
    Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn j) v⟩

/-- **Leaf A, proved.** -/
theorem gridPushoffTarget_holds : gridPushoffTarget := by
  intro B Z _ _ C ι hC hdead hflat x y α β hαβ
  classical
  obtain ⟨H⟩ := hαβ
  -- 1. cover sets and the Lebesgue subdivision
  have hS : ∀ b : B, ∃ S : Set B, IsOpen S ∧ b ∈ S ∧ (S ⊆ Cᶜ ∨ LoopDead C ι S) := by
    intro b
    by_cases hb : b ∈ C
    · obtain ⟨V, hV, hbV, hL⟩ := hdead b hb
      exact ⟨V, hV, hbV, Or.inr hL⟩
    · exact ⟨Cᶜ, hC.isOpen_compl, hb, Or.inl subset_rfl⟩
  choose S hSo hSm hSt using hS
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (I × I))) isCompact_univ
    (c := fun z : I × I => H ⁻¹' S (H z)) (fun z => (hSo _).preimage H.continuous)
    (fun z _ => mem_iUnion.mpr ⟨z, hSm (H z)⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = m + 1 := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hn_def]; exact Nat.succ_pos m
  have hmesh : 1 / (n : ℝ) < δ := by rw [hn_def]; push_cast; exact hm
  have hcell : ∀ i j : Fin n, ∃ U : Set B, IsOpen U ∧
      H '' (Icc (standardTime n i.castSucc) (standardTime n i.succ) ×ˢ
        Icc (standardTime n j.castSucc) (standardTime n j.succ)) ⊆ U ∧ (U ⊆ Cᶜ ∨ LoopDead C ι U) := by
    intro i j
    obtain ⟨z', hz'⟩ := hball (standardTime n i.castSucc, standardTime n j.castSucc) (mem_univ _)
    refine ⟨S (H z'), hSo _, ?_, hSt _⟩
    rintro _ ⟨z, hz, rfl⟩
    apply hz'
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · simpa [dist_comm] using
        (DifferentialGeometry.Topology.VanKampen.Path.dist_standardTime_le hn i z.1 hz.1).trans_lt hmesh
    · simpa [dist_comm] using
        (DifferentialGeometry.Topology.VanKampen.Path.dist_standardTime_le hn j z.2 hz.2).trans_lt hmesh
  choose cs hcso hcsm hcst using hcell
  -- 2. vertex and edge regions
  let st : Fin (n + 1) → I := standardTime n
  let cell : Fin n × Fin n → Set (I × I) := fun c =>
    Icc (st c.1.castSucc) (st c.1.succ) ×ˢ Icc (st c.2.castSucc) (st c.2.succ)
  let Wv : Fin (n + 1) → Fin (n + 1) → Set B := fun i j =>
    ⋂ c ∈ {c : Fin n × Fin n | (st i, st j) ∈ cell c}, cs c.1 c.2
  let WT : Fin (n + 1) → Fin n → Set B := fun i j =>
    ⋂ c ∈ {c : Fin n × Fin n | ({st i} ×ˢ Icc (st j.castSucc) (st j.succ) : Set (I × I)) ⊆ cell c}, cs c.1 c.2
  let WS : Fin n → Fin (n + 1) → Set B := fun i j =>
    ⋂ c ∈ {c : Fin n × Fin n | (Icc (st i.castSucc) (st i.succ) ×ˢ {st j} : Set (I × I)) ⊆ cell c}, cs c.1 c.2
  have hopen : ∀ s : Set (Fin n × Fin n), IsOpen (⋂ c ∈ s, cs c.1 c.2) := fun s =>
    (Set.toFinite s).isOpen_biInter fun c _ => hcso c.1 c.2
  have hle : ∀ k : Fin n, st k.castSucc ≤ st k.succ := standardTime_castSucc_le_succ hn
  have hWv : ∀ i j, H (st i, st j) ∈ Wv i j := fun i j =>
    mem_iInter₂.mpr fun c hc => hcsm c.1 c.2 ⟨_, hc, rfl⟩
  have hvT₁ : ∀ i j, Wv i j.castSucc ⊆ WT i j := fun i j b hb =>
    mem_iInter₂.mpr fun c hc => mem_iInter₂.mp hb c (hc ⟨rfl, le_rfl, hle j⟩)
  have hvT₂ : ∀ i j, Wv i j.succ ⊆ WT i j := fun i j b hb =>
    mem_iInter₂.mpr fun c hc => mem_iInter₂.mp hb c (hc ⟨rfl, hle j, le_rfl⟩)
  have hvS₁ : ∀ i j, Wv i.castSucc j ⊆ WS i j := fun i j b hb =>
    mem_iInter₂.mpr fun c hc => mem_iInter₂.mp hb c (hc ⟨⟨le_rfl, hle i⟩, rfl⟩)
  have hvS₂ : ∀ i j, Wv i.succ j ⊆ WS i j := fun i j b hb =>
    mem_iInter₂.mpr fun c hc => mem_iInter₂.mp hb c (hc ⟨⟨hle i, le_rfl⟩, rfl⟩)
  have hTc₁ : ∀ i j : Fin n, WT i.castSucc j ⊆ cs i j := fun i j b hb =>
    mem_iInter₂.mp hb (i, j) (fun z hz => ⟨⟨(mem_singleton_iff.mp hz.1).symm ▸ le_rfl,
      (mem_singleton_iff.mp hz.1).symm ▸ hle i⟩, hz.2⟩)
  have hTc₂ : ∀ i j : Fin n, WT i.succ j ⊆ cs i j := fun i j b hb =>
    mem_iInter₂.mp hb (i, j) (fun z hz => ⟨⟨(mem_singleton_iff.mp hz.1).symm ▸ hle i,
      (mem_singleton_iff.mp hz.1).symm ▸ le_rfl⟩, hz.2⟩)
  have hSc₁ : ∀ i j : Fin n, WS i j.castSucc ⊆ cs i j := fun i j b hb =>
    mem_iInter₂.mp hb (i, j) (fun z hz => ⟨hz.1, ⟨(mem_singleton_iff.mp hz.2).symm ▸ le_rfl,
      (mem_singleton_iff.mp hz.2).symm ▸ hle j⟩⟩)
  have hSc₂ : ∀ i j : Fin n, WS i j.succ ⊆ cs i j := fun i j b hb =>
    mem_iInter₂.mp hb (i, j) (fun z hz => ⟨hz.1, ⟨(mem_singleton_iff.mp hz.2).symm ▸ hle j,
      (mem_singleton_iff.mp hz.2).symm ▸ le_rfl⟩⟩)
  -- 3. base paths: the literal grid edges of `H`
  let tLine : (i : Fin (n + 1)) → Path (H (st i, 0)) (H (st i, 1)) := fun i =>
    { toFun := fun t => H (st i, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  let sLine : (j : Fin (n + 1)) → Path (H (0, st j)) (H (1, st j)) := fun j =>
    { toFun := fun s => H (s, st j)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := rfl }
  let bt : (i : Fin (n + 1)) → (j : Fin n) → Path (H (st i, st j.castSucc)) (H (st i, st j.succ)) :=
    fun i j => (tLine i).subpath (st j.castSucc) (st j.succ)
  let bs : (i : Fin n) → (j : Fin (n + 1)) → Path (H (st i.castSucc, st j)) (H (st i.succ, st j)) :=
    fun i j => (sLine j).subpath (st i.castSucc) (st i.succ)
  have hbt : ∀ i j t, bt i j t ∈ WT i j := fun i j t =>
    mem_iInter₂.mpr fun c hc => hcsm c.1 c.2
      ⟨(st i, Set.Icc.convexComb (st j.castSucc) (st j.succ) t),
        hc ⟨mem_singleton _, mem_Icc_convexComb hn j t⟩, rfl⟩
  have hbs : ∀ i j t, bs i j t ∈ WS i j := fun i j t =>
    mem_iInter₂.mpr fun c hc => hcsm c.1 c.2
      ⟨(Set.Icc.convexComb (st i.castSucc) (st i.succ) t, st j),
        hc ⟨mem_Icc_convexComb hn i t, mem_singleton _⟩, rfl⟩
  -- 4. pushed vertices and edges
  choose P wh hPC hwh hPeq using fun i j => vertex_exists hflat (hopen _) (H (st i, st j)) (hWv i j)
  choose ET hET hETb using fun (i : Fin (n + 1)) (j : Fin n) =>
    edge_exists hflat hC (hopen _) (wh i j.castSucc) (wh i j.succ) (bt i j) (hPC _ _) (hPC _ _)
      (fun t => hvT₁ i j (hwh _ _ t)) (fun t => hvT₂ i j (hwh _ _ t)) (hbt i j) (hPeq _ _) (hPeq _ _)
  choose ES hES hESb using fun (i : Fin n) (j : Fin (n + 1)) =>
    edge_exists hflat hC (hopen _) (wh i.castSucc j) (wh i.succ j) (bs i j) (hPC _ _) (hPC _ _)
      (fun t => hvS₁ i j (hwh _ _ t)) (fun t => hvS₂ i j (hwh _ _ t)) (hbs i j) (hPeq _ _) (hPeq _ _)
  let P' : Fin (n + 1) → Fin (n + 1) → ↥Cᶜ := fun i j => ⟨P i j, hPC i j⟩
  let ET' : (i : Fin (n + 1)) → (j : Fin n) → Path (P' i j.castSucc) (P' i j.succ) := fun i j =>
    liftOff (ET i j) _ _ fun t => (hET i j t).2
  let ES' : (i : Fin n) → (j : Fin (n + 1)) → Path (P' i.castSucc j) (P' i.succ j) := fun i j =>
    liftOff (ES i j) _ _ fun t => (hES i j t).2
  let pt : Fin (n + 1) → Fin (n + 1) → Z := fun i j => ι (P' i j)
  let ZT : (i : Fin (n + 1)) → (j : Fin n) → Path (pt i j.castSucc) (pt i j.succ) := fun i j =>
    (ET' i j).map ι.continuous
  let ZS : (i : Fin n) → (j : Fin (n + 1)) → Path (pt i.castSucc j) (pt i.succ j) := fun i j =>
    (ES' i j).map ι.continuous
  -- 5. every cell commutes in `Z`
  have hcomm : ∀ i j : Fin n,
      ((ZT i.castSucc j).trans (ZS i j.succ)).Homotopic ((ZS i j.castSucc).trans (ZT i.succ j)) := by
    intro i j
    rw [← Path.map_trans, ← Path.map_trans]
    rcases hcst i j with hY | hL
    · have hoff : ∀ z ∈ cell (i, j), H z ∉ C := fun z hz => hY (hcsm i j ⟨z, hz, rfl⟩)
      have e1 : ∀ t, ET i.castSucc j t = bt i.castSucc j t := hETb _ _ fun t =>
        hoff _ ⟨⟨le_rfl, hle i⟩, mem_Icc_convexComb hn j t⟩
      have e2 : ∀ t, ET i.succ j t = bt i.succ j t := hETb _ _ fun t =>
        hoff _ ⟨⟨hle i, le_rfl⟩, mem_Icc_convexComb hn j t⟩
      have e3 : ∀ t, ES i j.castSucc t = bs i j.castSucc t := hESb _ _ fun t =>
        hoff _ ⟨mem_Icc_convexComb hn i t, ⟨le_rfl, hle j⟩⟩
      have e4 : ∀ t, ES i j.succ t = bs i j.succ t := hESb _ _ fun t =>
        hoff _ ⟨mem_Icc_convexComb hn i t, ⟨hle j, le_rfl⟩⟩
      let F : C(I × I, ↥Cᶜ) :=
        ⟨fun u => ⟨H (Set.Icc.convexComb (st i.castSucc) (st i.succ) u.1,
            Set.Icc.convexComb (st j.castSucc) (st j.succ) u.2), hoff _ (mem_cell_convexComb hn i j u.1 u.2)⟩,
          (H.continuous.comp (((Set.Icc.continuous_convexComb _ _).comp continuous_fst).prodMk
            ((Set.Icc.continuous_convexComb _ _).comp continuous_snd))).subtype_mk _⟩
      have hsq := DifferentialGeometry.Topology.square_boundary_homotopic (ET' i.castSucc j) (ET' i.succ j)
        (ES' i j.castSucc) (ES' i j.succ) F
        (fun s => Subtype.ext (by
          change H _ = ET i.castSucc j s
          rw [e1, Set.Icc.convexComb_zero]
          rfl))
        (fun s => Subtype.ext (by
          change H _ = ET i.succ j s
          rw [e2, Set.Icc.convexComb_one]
          rfl))
        (fun t => Subtype.ext (by
          change H _ = ES i j.castSucc t
          rw [e3, Set.Icc.convexComb_zero]
          rfl))
        (fun t => Subtype.ext (by
          change H _ = ES i j.succ t
          rw [e4, Set.Icc.convexComb_one]
          rfl))
      exact hsq.map ι
    · exact hL _ _
        (trans_mem (S := {z : ↥Cᶜ | (z : B) ∈ cs i j}) (fun t => hTc₁ i j (hET _ _ t).1)
          (fun t => hSc₂ i j (hES _ _ t).1))
        (trans_mem (S := {z : ↥Cᶜ | (z : B) ∈ cs i j}) (fun t => hSc₁ i j (hES _ _ t).1)
          (fun t => hTc₂ i j (hET _ _ t).1))
  -- 6. rows paste; boundary columns are constant
  let Rw : (i : Fin (n + 1)) → Path (pt i 0) (pt i (Fin.last n)) := fun i => Path.concat (pt i) (ZT i)
  have hrow : ∀ i : Fin n,
      ((Rw i.castSucc).trans (ZS i (Fin.last n))).Homotopic ((ZS i 0).trans (Rw i.succ)) := fun i =>
    ladder n (pt i.castSucc) (pt i.succ) (ZT i.castSucc) (ZT i.succ) (ZS i) (hcomm i)
  have hH0 : ∀ s : I, H (s, st 0) = (x : B) := fun s => by
    change H (s, standardTime n 0) = _
    rw [standardTime_zero]
    exact H.source s
  have hHL : ∀ s : I, H (s, st (Fin.last n)) = (y : B) := fun s => by
    change H (s, standardTime n (Fin.last n)) = _
    rw [standardTime_last hn]
    exact H.target s
  have hP0 : ∀ i, P i 0 = (x : B) := fun i => by
    rw [hPeq i 0 (by rw [hH0]; exact x.2), hH0]
  have hPL : ∀ i, P i (Fin.last n) = (y : B) := fun i => by
    rw [hPeq i (Fin.last n) (by rw [hHL]; exact y.2), hHL]
  have hpt0 : ∀ i, pt i 0 = ι x := fun i => congrArg ι (Subtype.ext (hP0 i))
  have hptL : ∀ i, pt i (Fin.last n) = ι y := fun i => congrArg ι (Subtype.ext (hPL i))
  have hZS0 : ∀ i t, ZS i 0 t = ι x := fun i t => by
    change ι ⟨ES i 0 t, _⟩ = ι x
    congr 1
    apply Subtype.ext
    change ES i 0 t = (x : B)
    rw [hESb i 0 (fun t => by change H _ ∉ C; rw [hH0]; exact x.2) t]
    exact hH0 _
  have hZSL : ∀ i t, ZS i (Fin.last n) t = ι y := fun i t => by
    change ι ⟨ES i (Fin.last n) t, _⟩ = ι y
    congr 1
    apply Subtype.ext
    change ES i (Fin.last n) t = (y : B)
    rw [hESb i (Fin.last n) (fun t => by change H _ ∉ C; rw [hHL]; exact y.2) t]
    exact hHL _
  let cst : (i : Fin (n + 1)) → Path (ι x) (pt i 0) := fun i => (Path.refl (ι x)).cast rfl (hpt0 i)
  let cen : (i : Fin (n + 1)) → Path (pt i (Fin.last n)) (ι y) := fun i => (Path.refl (ι y)).cast (hptL i) rfl
  let Dfull : Fin (n + 1) → Path (ι x) (ι y) := fun i => (cst i).trans ((Rw i).trans (cen i))
  have hstep : ∀ i : Fin n, (Dfull i.castSucc).Homotopic (Dfull i.succ) := by
    intro i
    have hcen : cen i.castSucc = (ZS i (Fin.last n)).trans (cen i.succ) :=
      path_eq_of_const (fun _ => rfl) (trans_const (hZSL i) (fun _ => rfl))
    have hcst : (cst i.castSucc).trans (ZS i 0) = cst i.succ :=
      path_eq_of_const (trans_const (fun _ => rfl) (hZS0 i)) (fun _ => rfl)
    change ((cst i.castSucc).trans ((Rw i.castSucc).trans (cen i.castSucc))).Homotopic
      ((cst i.succ).trans ((Rw i.succ).trans (cen i.succ)))
    rw [hcen, ← hcst]
    exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) ((homotopic_assoc _ _ _).symm.trans
      ((Path.Homotopic.hcomp (hrow i) (Path.Homotopic.refl _)).trans (homotopic_assoc _ _ _)))).trans
        (homotopic_assoc _ _ _).symm
  have hchain : ∀ (k : ℕ) (hk : k ≤ n), (Dfull 0).Homotopic (Dfull ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Path.Homotopic.refl _
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hstep ⟨k, hk⟩)
  -- 7. the boundary rows are the two given paths
  have hrowEnd : ∀ (i : Fin (n + 1)) (γ : Path x y), (∀ t, H (st i, t) = (γ t : B)) →
      (Dfull i).Homotopic (γ.map ι.continuous) := by
    intro i γ hγ
    have hpγ : ∀ k, pt i k = (γ.map ι.continuous) (st k) := fun k => by
      change ι (P' i k) = ι (γ (st k))
      congr 1
      apply Subtype.ext
      change P i k = (γ (st k) : B)
      rw [hPeq i k (by rw [hγ]; exact (γ (st k)).2), hγ]
    have hF : ∀ k t, ZT i k t = ((γ.map ι.continuous).subpath (st k.castSucc) (st k.succ)) t := fun k t => by
      change ι ⟨ET i k t, _⟩ = ι (γ _)
      congr 1
      apply Subtype.ext
      change ET i k t = (γ _ : B)
      rw [hETb i k (fun t => by change H _ ∉ C; rw [hγ]; exact (γ _).2) t]
      exact hγ _
    have hc := concat_congr (pt i) (fun k => (γ.map ι.continuous) (st k)) hpγ (ZT i)
      (fun k => (γ.map ι.continuous).subpath (st k.castSucc) (st k.succ)) hF
    have hsub := Path.Homotopic.concat_subpath (γ.map ι.continuous) st
    rw [subpath_eq_cast (γ.map ι.continuous) (standardTime_zero n) (standardTime_last hn)] at hsub
    refine sandwich_homotopic (γ.map ι.continuous) ((hpγ 0).trans (by
        change (γ.map ι.continuous) (standardTime n 0) = _
        rw [standardTime_zero, Path.source])) ((hpγ (Fin.last n)).trans (by
        change (γ.map ι.continuous) (standardTime n (Fin.last n)) = _
        rw [standardTime_last hn, Path.target])) (Rw i) ?_ (cst i) (cen i) (fun _ => rfl) (fun _ => rfl)
    change (Path.concat (pt i) (ZT i)).Homotopic _
    rw [hc]
    exact hsub.pathCast _ _
  have h0 := hrowEnd 0 α (fun t => by
    change H (standardTime n 0, t) = _
    rw [standardTime_zero]
    exact H.apply_zero t)
  have h1 := hrowEnd (Fin.last n) β (fun t => by
    change H (standardTime n (Fin.last n), t) = _
    rw [standardTime_last hn]
    exact H.apply_one t)
  exact h0.symm.trans ((hchain n le_rfl).trans h1)

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.gridPushoffTarget_holds
