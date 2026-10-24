import DifferentialGeometry.Topology.VanKampen.Subdivision
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Generic pushoff of paths off a closed set `C`.

`C` must have, around each of its points, a GOOD neighbourhood `V`: any two paths in `V` with the same endpoints are
homotopic, and `V − C` is path-connected inside `V`. Every point of `C` must also admit short whiskers off `C` inside
any of its open neighbourhoods. Then every path with both endpoints off `C` is homotopic rel endpoints to a path off
`C`.

The proof: a Lebesgue subdivision (DG `standardSubpath`), then induction over Mathlib `Path.concat`. The whisker at
each vertex lies in the intersection of the adjacent pieces. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function unitInterval Metric
open DifferentialGeometry.Topology.VanKampen (standardTime standardSubpath standardConcat
  standardConcat_quotient_eq standardTime_zero standardTime_last)

section Pushoff
variable {B : Type*} [TopologicalSpace B] (C : Set B)

/-- A good neighbourhood for pushing paths off `C`. -/
structure GoodNbhd (V : Set B) : Prop where
  isOpen : IsOpen V
  homotopic : ∀ {p q : B} (α β : Path p q), (∀ t, α t ∈ V) → (∀ t, β t ∈ V) → α.Homotopic β
  joined : ∀ p ∈ V, p ∉ C → ∀ q ∈ V, q ∉ C → ∃ α : Path p q, ∀ t, α t ∈ V ∧ α t ∉ C

/-- A cover piece: an open set that avoids `C`, or a good neighbourhood. -/
def Piece (W : Set B) : Prop := IsOpen W ∧ (W ∩ C = ∅ ∨ GoodNbhd C W)

/-- Short whiskers off `C` inside every neighbourhood of every point of `C`. -/
def Whiskers : Prop :=
  ∀ x ∈ C, ∀ U : Set B, IsOpen U → x ∈ U → ∃ (p : B) (e : Path x p), p ∉ C ∧ ∀ t, e t ∈ U

variable {C}

theorem trans_mem {S : Set B} {x y z : B} {γ : Path x y} {γ' : Path y z} (h : ∀ t, γ t ∈ S)
    (h' : ∀ t, γ' t ∈ S) (t : I) : (γ.trans γ') t ∈ S := by
  have hr : (γ.trans γ') t ∈ range (γ.trans γ') := mem_range_self t
  rw [Path.trans_range] at hr
  rcases hr with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h s
  · rw [← hs]; exact h' s

theorem symm_mem {S : Set B} {x y : B} {γ : Path x y} (h : ∀ t, γ t ∈ S) (t : I) : γ.symm t ∈ S :=
  h (unitInterval.symm t)

theorem trans_not_mem {x y z : B} {γ : Path x y} {γ' : Path y z} (h : ∀ t, γ t ∉ C)
    (h' : ∀ t, γ' t ∉ C) (t : I) : (γ.trans γ') t ∉ C :=
  trans_mem (S := Cᶜ) h h' t

/-- Replace a path inside one cover piece, endpoints off `C`. -/
theorem piece_replace {W : Set B} (hW : Piece C W) {p q : B} (hp : p ∉ C) (hq : q ∉ C)
    (Q : Path p q) (hQ : ∀ t, Q t ∈ W) : ∃ R : Path p q, (∀ t, R t ∉ C) ∧ Q.Homotopic R := by
  rcases hW.2 with h | h
  · exact ⟨Q, fun t hc => (eq_empty_iff_forall_notMem.mp h) (Q t) ⟨hQ t, hc⟩, Path.Homotopic.refl Q⟩
  · have hp' : p ∈ W := Q.source ▸ hQ 0
    have hq' : q ∈ W := Q.target ▸ hQ 1
    obtain ⟨α, hα⟩ := h.joined p hp' hp q hq' hq
    exact ⟨α, fun t => (hα t).2, h.homotopic Q α hQ (fun t => (hα t).1)⟩

/-- Groupoid bookkeeping: insert a whisker and its inverse. -/
theorem insert_whisker {x y z w : B} (A : Path x y) (e₁ : Path y z) (M : Path y w) :
    (A.trans M).Homotopic ((A.trans e₁).trans (e₁.symm.trans M)) := by
  have h1 : (A.trans M).Homotopic (A.trans ((Path.refl y).trans M)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl A) (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans M⟩)
  have h2 : (A.trans ((Path.refl y).trans M)).Homotopic (A.trans ((e₁.trans e₁.symm).trans M)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl A)
      (Path.Homotopic.hcomp ⟨Path.Homotopy.reflTransSymm e₁⟩ (Path.Homotopic.refl M))
  have h3 : (A.trans ((e₁.trans e₁.symm).trans M)).Homotopic (A.trans (e₁.trans (e₁.symm.trans M))) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl A) ⟨Path.Homotopy.transAssoc e₁ e₁.symm M⟩
  have h4 : (A.trans (e₁.trans (e₁.symm.trans M))).Homotopic ((A.trans e₁).trans (e₁.symm.trans M)) :=
    Path.Homotopic.symm ⟨Path.Homotopy.transAssoc A e₁ (e₁.symm.trans M)⟩
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Inductive step over concatenations, with a free terminal whisker.** -/
theorem concat_pushoff_aux (hwh : Whiskers C) : ∀ (n : ℕ) (v : Fin (n + 1) → B)
    (F : ∀ k : Fin n, Path (v k.castSucc) (v k.succ)) (W : Fin n → Set B),
    (∀ k, Piece C (W k)) → (∀ k t, F k t ∈ W k) → v 0 ∉ C →
    ∀ U : Set B, IsOpen U → v (Fin.last n) ∈ U →
    ∃ (p : B) (e : Path (v (Fin.last n)) p) (δ' : Path (v 0) p),
      p ∉ C ∧ (∀ t, δ' t ∉ C) ∧ (∀ t, e t ∈ U) ∧ ((Path.concat v F).trans e).Homotopic δ' := by
  intro n
  induction n with
  | zero =>
    intro v F W _ _ h0 U _ hU
    refine ⟨v 0, Path.refl _, Path.refl _, h0, fun _ => h0, fun _ => hU, ?_⟩
    rw [Path.concat_zero]
    exact ⟨Path.Homotopy.transRefl _⟩
  | succ m ih =>
    intro v F W hW hF h0 U hUo hU
    obtain ⟨p₁, e₁, δ₁, hp₁, hδ₁, he₁, hh₁⟩ := ih (v ∘ Fin.castSucc) (fun k => F k.castSucc)
      (fun k => W k.castSucc) (fun k => hW k.castSucc) (fun k t => hF k.castSucc t) h0
      (W (Fin.last m)) (hW (Fin.last m)).1 (by
        have h := hF (Fin.last m) 0
        rw [(F (Fin.last m)).source] at h
        exact h)
    let s := F (Fin.last m)
    have hs : ∀ t, s t ∈ W (Fin.last m) := hF (Fin.last m)
    let Q : Path p₁ (v (Fin.last (m + 1))) := e₁.symm.trans s
    have hQ : ∀ t, Q t ∈ W (Fin.last m) := trans_mem (symm_mem he₁) hs
    have hb : v (Fin.last (m + 1)) ∈ W (Fin.last m) := s.target ▸ hs 1
    obtain ⟨p, e, hp, he⟩ : ∃ (p : B) (e : Path (v (Fin.last (m + 1))) p),
        p ∉ C ∧ ∀ t, e t ∈ U ∩ W (Fin.last m) := by
      by_cases hbC : v (Fin.last (m + 1)) ∈ C
      · exact hwh _ hbC _ (hUo.inter (hW (Fin.last m)).1) ⟨hU, hb⟩
      · exact ⟨_, Path.refl _, hbC, fun _ => ⟨hU, hb⟩⟩
    obtain ⟨R, hR, hQR⟩ := piece_replace (hW (Fin.last m)) hp₁ hp (Q.trans e)
      (trans_mem hQ (fun t => (he t).2))
    refine ⟨p, e, δ₁.trans R, hp, trans_not_mem hδ₁ hR, fun t => (he t).1, ?_⟩
    rw [Path.concat_succ]
    let A := Path.concat (v ∘ Fin.castSucc) (fun k => F k.castSucc)
    have k1 : ((A.trans s).trans e).Homotopic (A.trans (s.trans e)) := ⟨Path.Homotopy.transAssoc A s e⟩
    have k2 := insert_whisker A e₁ (s.trans e)
    have k3 : ((A.trans e₁).trans (e₁.symm.trans (s.trans e))).Homotopic (δ₁.trans ((e₁.symm.trans s).trans e)) :=
      Path.Homotopic.hcomp hh₁ (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc e₁.symm s e⟩)
    have k4 : (δ₁.trans ((e₁.symm.trans s).trans e)).Homotopic (δ₁.trans R) :=
      Path.Homotopic.hcomp (Path.Homotopic.refl δ₁) hQR
    exact k1.trans (k2.trans (k3.trans k4))

/-- **Concatenations with both ends off `C`.** -/
theorem concat_pushoff (hwh : Whiskers C) (m : ℕ) (v : Fin (m + 2) → B)
    (F : ∀ k : Fin (m + 1), Path (v k.castSucc) (v k.succ)) (W : Fin (m + 1) → Set B)
    (hW : ∀ k, Piece C (W k)) (hF : ∀ k t, F k t ∈ W k) (h0 : v 0 ∉ C) (hl : v (Fin.last (m + 1)) ∉ C) :
    ∃ δ' : Path (v 0) (v (Fin.last (m + 1))), (∀ t, δ' t ∉ C) ∧ (Path.concat v F).Homotopic δ' := by
  obtain ⟨p₁, e₁, δ₁, hp₁, hδ₁, he₁, hh₁⟩ := concat_pushoff_aux hwh m (v ∘ Fin.castSucc)
    (fun k => F k.castSucc) (fun k => W k.castSucc) (fun k => hW k.castSucc) (fun k t => hF k.castSucc t) h0
    (W (Fin.last m)) (hW (Fin.last m)).1 (by
        have h := hF (Fin.last m) 0
        rw [(F (Fin.last m)).source] at h
        exact h)
  let s := F (Fin.last m)
  have hs : ∀ t, s t ∈ W (Fin.last m) := hF (Fin.last m)
  obtain ⟨R, hR, hQR⟩ := piece_replace (hW (Fin.last m)) hp₁ hl (e₁.symm.trans s)
    (trans_mem (symm_mem he₁) hs)
  refine ⟨δ₁.trans R, trans_not_mem hδ₁ hR, ?_⟩
  rw [Path.concat_succ]
  let A := Path.concat (v ∘ Fin.castSucc) (fun k => F k.castSucc)
  have k2 := insert_whisker A e₁ s
  exact k2.trans (Path.Homotopic.hcomp hh₁ hQR)

/-- **Pushoff of paths off `C`.** -/
theorem path_pushoff (hC : IsClosed C) (hloc : ∀ x ∈ C, ∃ V, x ∈ V ∧ GoodNbhd C V) (hwh : Whiskers C)
    {a b : B} (ha : a ∉ C) (hb : b ∉ C) (δ : Path a b) :
    ∃ δ' : Path a b, (∀ t, δ' t ∉ C) ∧ δ.Homotopic δ' := by
  classical
  let W : I → Set B := fun t => if h : δ t ∈ C then Classical.choose (hloc _ h) else Cᶜ
  have hWpiece : ∀ t, Piece C (W t) := by
    intro t
    by_cases h : δ t ∈ C
    · have hs := (Classical.choose_spec (hloc _ h)).2
      simp only [W]
      rw [dite_eq_left h]
      exact ⟨hs.isOpen, Or.inr hs⟩
    · simp only [W]
      rw [dite_eq_right h]
      exact ⟨hC.isOpen_compl, Or.inl (compl_inter_self C)⟩
  have hWmem : ∀ t, δ t ∈ W t := by
    intro t
    by_cases h : δ t ∈ C
    · simp only [W]
      rw [dite_eq_left h]
      exact (Classical.choose_spec (hloc _ h)).1
    · simp only [W]
      rw [dite_eq_right h]
      exact h
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I)) isCompact_univ
    (c := fun t => δ ⁻¹' W t) (fun t => (hWpiece t).1.preimage δ.continuous)
    (fun t _ => mem_iUnion.mpr ⟨t, hWmem t⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hN : 0 < m + 1 := Nat.succ_pos m
  let T : Fin (m + 1) → I := fun k => Classical.choose (hleb (standardTime (m + 1) k.castSucc) (mem_univ _))
  have hT : ∀ k, ball (standardTime (m + 1) k.castSucc) ε ⊆ δ ⁻¹' W (T k) := fun k =>
    Classical.choose_spec (hleb (standardTime (m + 1) k.castSucc) (mem_univ _))
  have hF : ∀ (k : Fin (m + 1)) (s : I), standardSubpath δ k s ∈ W (T k) := by
    intro k s
    apply hT k
    rw [mem_ball, Subtype.dist_eq]
    change |((Set.Icc.convexComb (standardTime (m + 1) k.castSucc) (standardTime (m + 1) k.succ) s : I) : ℝ) -
      (standardTime (m + 1) k.castSucc : ℝ)| < ε
    rw [Set.Icc.coe_convexComb]
    have hd := DifferentialGeometry.Topology.VanKampen.standardTime_succ_sub_castSucc hN k
    have hle := DifferentialGeometry.Topology.VanKampen.standardTime_castSucc_le_succ hN k
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hpos : (0 : ℝ) ≤ (s : ℝ) * ((standardTime (m + 1) k.succ : ℝ) - standardTime (m + 1) k.castSucc) :=
      mul_nonneg hs0 (sub_nonneg.mpr hle)
    have hval : (1 - (s : ℝ)) * (standardTime (m + 1) k.castSucc : ℝ) + (s : ℝ) * standardTime (m + 1) k.succ -
        standardTime (m + 1) k.castSucc =
        (s : ℝ) * ((standardTime (m + 1) k.succ : ℝ) - standardTime (m + 1) k.castSucc) := by ring
    rw [hval, abs_of_nonneg hpos, hd]
    have hm' : 1 / ((m : ℝ) + 1) < ε := hm
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc (s : ℝ) * (1 / ((m : ℝ) + 1)) ≤ 1 * (1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ < ε := by rw [one_mul]; exact hm'
  let v : Fin (m + 2) → B := δ ∘ standardTime (m + 1)
  have hv0 : v 0 ∉ C := by
    change δ (standardTime (m + 1) 0) ∉ C
    rw [standardTime_zero, δ.source]
    exact ha
  have hvl : v (Fin.last (m + 1)) ∉ C := by
    change δ (standardTime (m + 1) (Fin.last (m + 1))) ∉ C
    rw [standardTime_last hN, δ.target]
    exact hb
  obtain ⟨δ', hδ', hh⟩ := concat_pushoff hwh m v (standardSubpath δ) (fun k => W (T k))
    (fun k => hWpiece (T k)) hF hv0 hvl
  have hx : a = δ (standardTime (m + 1) 0) := by simp
  have hy : b = δ (standardTime (m + 1) (Fin.last (m + 1))) := by simp [standardTime_last hN]
  refine ⟨δ'.cast hx hy, fun t => hδ' t, ?_⟩
  have h1 : δ.Homotopic (standardConcat δ hN) :=
    Path.Homotopic.Quotient.eq.mp (standardConcat_quotient_eq δ hN).symm
  exact h1.trans (hh.pathCast hx hy)

end Pushoff


/-! ## Flat convex chart pieces supply the local data -/

section Flat
variable {B : Type*} [TopologicalSpace B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flat convex chart piece for `C`: an open embedding of a convex set `K` pulling `C` back to `P`. The
complement `K \ P` must be path-connected and dense in `K`. -/
structure FlatPiece (C : Set B) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Set E
  convex : Convex ℝ K
  P : Set E
  Φ : K → B
  emb : IsOpenEmbedding Φ
  core : ∀ k : K, Φ k ∈ C ↔ (k : E) ∈ P
  conn : IsPathConnected (K \ P)
  dense : ∀ y ∈ K, ∀ r > 0, ∃ q ∈ K, q ∉ P ∧ dist q y < r

variable {C : Set B}

/-- Paths in the range of a flat piece with the same endpoints are homotopic. -/
theorem FlatPiece.homotopic (F : FlatPiece C E) {p q : B} (α β : Path p q)
    (hα : ∀ t, α t ∈ range F.Φ) (hβ : ∀ t, β t ∈ range F.Φ) : α.Homotopic β := by
  let e := F.emb.isEmbedding.toHomeomorph
  have hp : p ∈ range F.Φ := α.source ▸ hα 0
  have hq : q ∈ range F.Φ := α.target ▸ hα 1
  let lift : ∀ γ : Path p q, (∀ t, γ t ∈ range F.Φ) → Path (e.symm ⟨p, hp⟩) (e.symm ⟨q, hq⟩) :=
    fun γ hγ =>
      { toFun := fun t => e.symm ⟨γ t, hγ t⟩
        continuous_toFun := e.symm.continuous.comp (γ.continuous.subtype_mk _)
        source' := by
          change e.symm ⟨γ 0, hγ 0⟩ = e.symm ⟨p, hp⟩
          congr 1
          exact Subtype.ext γ.source
        target' := by
          change e.symm ⟨γ 1, hγ 1⟩ = e.symm ⟨q, hq⟩
          congr 1
          exact Subtype.ext γ.target }
  have hK : F.K.Nonempty := ⟨_, (e.symm ⟨p, hp⟩).2⟩
  have : ContractibleSpace F.K := F.convex.contractibleSpace hK
  have hh : (lift α hα).Homotopic (lift β hβ) := SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hh.map ⟨F.Φ, F.emb.continuous⟩
  have h1 : p = F.Φ (e.symm ⟨p, hp⟩) := (congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)).symm
  have h2 : q = F.Φ (e.symm ⟨q, hq⟩) := (congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)).symm
  have hback : ∀ (γ : Path p q) (hγ : ∀ t, γ t ∈ range F.Φ),
      ((lift γ hγ).map F.emb.continuous).cast h1 h2 = γ := by
    intro γ hγ
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ t, hγ t⟩)
  rw [← hback α hα, ← hback β hβ]
  exact hmap.pathCast h1 h2

/-- The range of a flat piece minus `C` is joined inside the range minus `C`. -/
theorem FlatPiece.joined (F : FlatPiece C E) :
    ∀ p ∈ range F.Φ, p ∉ C → ∀ q ∈ range F.Φ, q ∉ C → ∃ α : Path p q, ∀ t, α t ∈ range F.Φ ∧ α t ∉ C := by
  rintro _ ⟨kp, rfl⟩ hpC _ ⟨kq, rfl⟩ hqC
  have hkp : (kp : E) ∈ F.K \ F.P := ⟨kp.2, fun h => hpC ((F.core kp).mpr h)⟩
  have hkq : (kq : E) ∈ F.K \ F.P := ⟨kq.2, fun h => hqC ((F.core kq).mpr h)⟩
  have hJ := F.conn.joinedIn _ hkp _ hkq
  let γ := hJ.somePath
  have hγ : ∀ t, γ t ∈ F.K \ F.P := hJ.somePath_mem
  let γK : Path kp kq :=
    { toFun := fun t => ⟨γ t, (hγ t).1⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ⟨γK.map F.emb.continuous, fun t => ⟨⟨_, rfl⟩, fun h => (hγ t).2 ((F.core _).mp h)⟩⟩

/-- Short whiskers off `C` from points of a flat piece. -/
theorem FlatPiece.whisker (F : FlatPiece C E) (k₀ : F.K) (U : Set B) (hU : IsOpen U) (hx : F.Φ k₀ ∈ U) :
    ∃ (p : B) (e : Path (F.Φ k₀) p), p ∉ C ∧ ∀ t, e t ∈ U := by
  have hpre : IsOpen (F.Φ ⁻¹' U) := hU.preimage F.emb.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre k₀ hx
  obtain ⟨q, hqK, hqP, hqd⟩ := F.dense k₀ k₀.2 r hr
  have hconv : Convex ℝ (F.K ∩ Metric.ball (k₀ : E) r) := F.convex.inter (convex_ball _ _)
  have hJ := (hconv.isPathConnected ⟨k₀, k₀.2, Metric.mem_ball_self hr⟩).joinedIn
    _ ⟨k₀.2, Metric.mem_ball_self hr⟩ q ⟨hqK, by rw [Metric.mem_ball]; exact hqd⟩
  let γ := hJ.somePath
  have hγ := hJ.somePath_mem
  let γK : Path k₀ ⟨q, hqK⟩ :=
    { toFun := fun t => ⟨γ t, (hγ t).1⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ⟨F.Φ ⟨q, hqK⟩, γK.map F.emb.continuous, fun h => hqP ((F.core _).mp h), fun t => ?_⟩
  apply hball
  change dist (⟨γ t, (hγ t).1⟩ : F.K) k₀ < r
  rw [Subtype.dist_eq]
  exact (hγ t).2

/-- A flat piece gives a good neighbourhood. -/
theorem FlatPiece.goodNbhd (F : FlatPiece C E) : GoodNbhd C (range F.Φ) :=
  ⟨F.emb.isOpen_range, fun α β hα hβ => F.homotopic α β hα hβ, F.joined⟩

/-- **Path pushoff from flat pieces.** If every point of the closed set `C` lies in a flat piece, every path with
ends off `C` is homotopic rel endpoints to a path off `C`. -/
theorem path_pushoff_of_flat (hC : IsClosed C) (hflat : ∀ x ∈ C, ∃ F : FlatPiece C E, x ∈ range F.Φ)
    {a b : B} (ha : a ∉ C) (hb : b ∉ C) (δ : Path a b) :
    ∃ δ' : Path a b, (∀ t, δ' t ∉ C) ∧ δ.Homotopic δ' := by
  refine path_pushoff hC (fun x hx => ?_) (fun x hx U hU hxU => ?_) ha hb δ
  · obtain ⟨F, hF⟩ := hflat x hx
    exact ⟨_, hF, F.goodNbhd⟩
  · obtain ⟨F, k₀, rfl⟩ := hflat x hx
    exact F.whisker k₀ U hU hxU

end Flat

end Poincare4D.ActualLowSpinePi1Proof
