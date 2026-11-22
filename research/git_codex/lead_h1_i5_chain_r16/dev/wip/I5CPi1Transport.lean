import I5CPi1Cocore
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-!
# §10 H1 Improvement 5 (`I5C`) — `GeneratesPi1Normal` & `StratRetract` transport helpers

Proved helpers for `I5CPi1Transfer` and `I5CInv123`:
* `retractBall`, `retractBall_continuous`, `retractBall_mem`, `retractBall_eq_of_mem`
* `generatesPi1Normal_pushforward`, `generatesPi1Normal_drop_null`, `generatesPi1Normal_pullback`
* `stratRetract_path_homotopic_into`, `stratRetract_homotopyEquiv`
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def retractBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

theorem retractBall_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ closedBall (0 : E) 1) : retractBall x = x := by
  simp [retractBall, mem_closedBall_zero_iff.mp hx]

theorem retractBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    retractBall x ∈ closedBall (0 : E) 1 := by
  unfold retractBall
  split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one (not_le.mp h)))]

theorem retractBall_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (retractBall (E := E)) := by
  have h1 : IsClosed {x : E | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {x : E | 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hc1 : ContinuousOn (retractBall (E := E)) {x : E | ‖x‖ ≤ 1} :=
    continuous_id.continuousOn.congr fun x hx => by simp [retractBall, hx]
  have hc2 : ContinuousOn (retractBall (E := E)) {x : E | 1 ≤ ‖x‖} := by
    have hc : ContinuousOn (fun x : E => ‖x‖⁻¹ • x) {x : E | 1 ≤ ‖x‖} :=
      (continuous_norm.continuousOn.inv₀ (fun x hx => by
        have : (1 : ℝ) ≤ ‖x‖ := hx; linarith)).smul continuous_id.continuousOn
    refine hc.congr fun x hx => ?_
    unfold retractBall
    split_ifs with hle
    · have h1' : ‖x‖ = 1 := le_antisymm hle hx
      rw [h1', inv_one, one_smul]
    · rfl
  have hu := hc1.union_of_isClosed hc2 h1 h2
  have hcov : {x : E | ‖x‖ ≤ 1} ∪ {x : E | 1 ≤ ‖x‖} = univ := by
    ext x; simp [le_total]
  rwa [hcov, continuousOn_univ] at hu

private theorem map_changeBasepoint {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (f : C(M, T)) {x b : M} (β : Path x b) (γ : Path b b) :
    FundamentalGroup.map f x (fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦γ⟧)) =
      fundamentalGroupChangeBasepoint (β.map f.continuous)
        (CategoryTheory.End.of ⟦γ.map f.continuous⟧) := by
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (((β.trans γ).trans β.symm).map f.continuous) =
    Path.Homotopic.Quotient.mk (((β.map f.continuous).trans (γ.map f.continuous)).trans
      (β.map f.continuous).symm)
  simp only [Path.map_trans, Path.map_symm]

theorem generatesPi1Normal_pushforward {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (f : C(M, T)) (hpi0 : ∀ z : T, ∃ x : M, Joined z (f x))
    (hpi1 : ∀ x : M, Surjective (FundamentalGroup.map f x))
    {r : ℕ} {base : Fin r → M} {loop : ∀ i, Path (base i) (base i)}
    (hgen : GeneratesPi1Normal base loop) :
    GeneratesPi1Normal (fun i => f (base i)) (fun i => (loop i).map f.continuous) := by
  intro z
  obtain ⟨x, ⟨α⟩⟩ := hpi0 z
  let Φ := FundamentalGroup.map f x
  let S_M : Set (FundamentalGroup M x) :=
    { g | ∃ (i : Fin r) (β : Path x (base i)),
      g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦loop i⟧) }
  let S_T_fx : Set (FundamentalGroup T (f x)) :=
    { g | ∃ (i : Fin r) (β : Path (f x) (f (base i))),
      g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦(loop i).map f.continuous⟧) }
  let S_T_z : Set (FundamentalGroup T z) :=
    { g | ∃ (i : Fin r) (β : Path z (f (base i))),
      g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦(loop i).map f.continuous⟧) }
  have himg : Φ '' S_M ⊆ S_T_fx := by
    rintro _ ⟨_, ⟨i, β, rfl⟩, rfl⟩
    exact ⟨i, β.map f.continuous, map_changeBasepoint f β (loop i)⟩
  have hfx_top : Subgroup.normalClosure S_T_fx = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨g₀, rfl⟩ := hpi1 x g
    have hg₀ : g₀ ∈ Subgroup.normalClosure S_M := by rw [hgen x]; trivial
    have hle : Subgroup.normalClosure S_M ≤ Subgroup.comap Φ (Subgroup.normalClosure S_T_fx) :=
      Subgroup.normalClosure_le_normal fun s hs => Subgroup.subset_normalClosure (himg ⟨s, hs, rfl⟩)
    exact hle hg₀
  let e := fundamentalGroupChangeBasepoint α
  have hconj : ∀ g ∈ S_T_fx, e g ∈ S_T_z := by
    rintro _ ⟨i, β, rfl⟩
    refine ⟨i, α.trans β, ?_⟩
    apply CategoryTheory.End.ext
    change (⟦α⟧.trans ((⟦β⟧.trans _).trans ⟦β⟧.symm)).trans ⟦α⟧.symm =
      (⟦α.trans β⟧.trans _).trans ⟦α.trans β⟧.symm
    have htr : (⟦α.trans β⟧ : Path.Homotopic.Quotient z (f (base i))) = ⟦α⟧.trans ⟦β⟧ := rfl
    have hsy : (⟦α.trans β⟧.symm : Path.Homotopic.Quotient (f (base i)) z) = ⟦β⟧.symm.trans ⟦α⟧.symm := by
      rw [htr]; exact Path.Homotopic.Quotient.symm_trans_eq_symm_trans _ _
    rw [htr, hsy]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  apply top_unique
  intro g _
  have hg' : e.symm g ∈ Subgroup.normalClosure S_T_fx := by rw [hfx_top]; trivial
  have hle : Subgroup.normalClosure S_T_fx ≤ Subgroup.comap e.toMonoidHom (Subgroup.normalClosure S_T_z) :=
    Subgroup.normalClosure_le_normal fun s hs => Subgroup.subset_normalClosure (hconj s hs)
  simpa using hle hg'

theorem generatesPi1Normal_drop_null {T : Type*} [TopologicalSpace T]
    {r : ℕ} {b₀ : T} {l₀ : Path b₀ b₀} {base : Fin r → T} {loop : ∀ i, Path (base i) (base i)}
    (hnull : l₀.Homotopic (Path.refl b₀))
    (hgen : GeneratesPi1Normal (Fin.cons b₀ base) (Fin.cons l₀ loop)) :
    GeneratesPi1Normal base loop := by
  intro x
  let S_tail : Set (FundamentalGroup T x) :=
    { g | ∃ (i : Fin r) (β : Path x (base i)),
      g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦loop i⟧) }
  have hle : Subgroup.normalClosure
      { g : FundamentalGroup T x | ∃ (i : Fin (r + 1)) (β : Path x (Fin.cons b₀ base i)),
        g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦Fin.cons l₀ loop i⟧) } ≤
      Subgroup.normalClosure S_tail := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, β, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · have hl1 : CategoryTheory.End.of ⟦l₀⟧ = (1 : FundamentalGroup T b₀) :=
        CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr hnull)
      simp only [Fin.cons_zero, hl1, map_one]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_normalClosure ⟨j, β, rfl⟩
  exact top_unique ((hgen x).symm.le.trans hle)

theorem generatesPi1Normal_pullback {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (g : C(M, T))
    (hpath : ∀ (a b : M) (β : Path (g a) (g b)), ∃ β' : Path a b, β.Homotopic (β'.map g.continuous))
    (hpi1 : ∀ y : M, Injective (FundamentalGroup.map g y))
    {r : ℕ} {base : Fin r → M} {loop : ∀ i, Path (base i) (base i)}
    (hgen : GeneratesPi1Normal (fun i => g (base i)) (fun i => (loop i).map g.continuous)) :
    GeneratesPi1Normal base loop := by
  intro y
  have hsurj : Surjective (FundamentalGroup.map g y) := by
    intro a; rcases a with ⟨a⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨δ, hδ⟩ := hpath y y γ
    exact ⟨CategoryTheory.End.of ⟦δ⟧, CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr hδ.symm)⟩
  let e := MulEquiv.ofBijective (FundamentalGroup.map g y) ⟨hpi1 y, hsurj⟩
  let S_M : Set (FundamentalGroup M y) :=
    { a | ∃ (i : Fin r) (β : Path y (base i)),
      a = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦loop i⟧) }
  let S_T : Set (FundamentalGroup T (g y)) :=
    { a | ∃ (i : Fin r) (β : Path (g y) (g (base i))),
      a = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦(loop i).map g.continuous⟧) }
  have hsub : S_T ⊆ Subgroup.map e.toMonoidHom (Subgroup.normalClosure S_M) := by
    rintro _ ⟨i, β, rfl⟩
    obtain ⟨β', hβ'⟩ := hpath y (base i) β
    refine ⟨fundamentalGroupChangeBasepoint β' (CategoryTheory.End.of ⟦loop i⟧),
      Subgroup.subset_normalClosure ⟨i, β', rfl⟩, ?_⟩
    change FundamentalGroup.map g y _ = _
    rw [map_changeBasepoint g β' (loop i)]
    apply CategoryTheory.End.ext
    have hq : (⟦β'.map g.continuous⟧ : Path.Homotopic.Quotient (g y) (g (base i))) = ⟦β⟧ :=
      Path.Homotopic.Quotient.eq.mpr hβ'.symm
    simp only [fundamentalGroupChangeBasepoint, hq]
  haveI : (Subgroup.map e.toMonoidHom (Subgroup.normalClosure S_M)).Normal :=
    Subgroup.map_normal _ _ e.surjective
  have htop : Subgroup.map e.toMonoidHom (Subgroup.normalClosure S_M) = ⊤ :=
    top_unique ((hgen (g y)).symm.le.trans (Subgroup.normalClosure_le_normal hsub))
  apply top_unique
  intro a _
  have ha : e a ∈ Subgroup.map e.toMonoidHom (Subgroup.normalClosure S_M) := by rw [htop]; trivial
  obtain ⟨a', ha', heq⟩ := ha
  exact e.injective heq ▸ ha'

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem stratRetract_path_homotopic_into {T K : Set (W U)} (h : StratRetract U T K)
    (a b : K) (γ : Path (⟨a.val, h.1 a.property⟩ : T) (⟨b.val, h.1 b.property⟩ : T)) :
    ∃ δ : Path a b, γ.Homotopic (δ.map (continuous_subtype_val.subtype_mk (fun x : K => h.1 x.property))) := by
  obtain ⟨hKT, H, h0, hstay, h1, hfix, _, _⟩ := h
  let δ : Path a b :=
    { toFun := fun t => ⟨H (1, γ t), h1 (γ t)⟩
      continuous_toFun := (H.continuous.comp (continuous_const.prodMk γ.continuous)).subtype_mk _
      source' := Subtype.ext (by rw [γ.source]; exact hfix 1 _ a.property)
      target' := Subtype.ext (by rw [γ.target]; exact hfix 1 _ b.property) }
  refine ⟨δ, ⟨{
    toFun := fun p => ⟨H (p.1, γ p.2), hstay p.1 (γ p.2)⟩
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := fun t => Subtype.ext (h0 (γ t))
    map_one_left := fun _ => rfl
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · exact Subtype.ext (by rw [γ.source]; exact hfix u _ a.property)
      · exact Subtype.ext (by rw [γ.target]; exact hfix u _ b.property) }⟩⟩

theorem stratRetract_homotopyEquiv {T K : Set (W U)} (h : StratRetract U T K) :
    ∃ e : K ≃ₕ T, e.toFun = ⟨fun x => ⟨x.val, h.1 x.property⟩,
      continuous_subtype_val.subtype_mk (fun x : K => h.1 x.property)⟩ := by
  obtain ⟨hKT, H, h0, hstay, h1, hfix, _, _⟩ := h
  let i : C(K, T) := ⟨fun x => ⟨x.val, hKT x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(T, K) := ⟨fun z => ⟨H (1, z), h1 z⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨{
    toFun := i
    invFun := r
    left_inv := ContinuousMap.Homotopic.of_eq (by
      ext x; exact hfix 1 ⟨x.val, hKT x.property⟩ x.property)
    right_inv := ⟨{
      toFun := fun p => ⟨H (⟨1 - p.1.val, sub_nonneg.mpr p.1.property.2, by linarith [p.1.property.1]⟩, p.2),
        hstay _ p.2⟩
      continuous_toFun := (H.continuous.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [i, r])
      map_one_left := fun z => Subtype.ext (by simpa using h0 z) }⟩ }, rfl⟩

end Poincare4D.H1.Handle.I5C
