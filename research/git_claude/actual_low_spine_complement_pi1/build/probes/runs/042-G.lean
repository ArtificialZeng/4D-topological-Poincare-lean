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

end Poincare4D.ActualLowSpinePi1Proof
