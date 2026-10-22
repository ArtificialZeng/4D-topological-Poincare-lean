import RoundTransportTarget
import DifferentialGeometry.Topology.Diffeomorph.Translation
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport

/-- An exact translation on a genuine neighborhood, in offset coordinates. -/
def TranslationGerm (f : Diff) (p q : ℂ) : Prop :=
  ∀ᶠ u in 𝓝 (0 : ℂ), f (p + u) = q + u

structure Supported (U : Set ℂ) where
  f : Diff
  carrier : Set ℂ
  compact : IsCompact carrier
  inside : carrier ⊆ U
  outside : EqOn f id carrierᶜ
  outside_inv : EqOn f.symm id carrierᶜ

def Supported.refl (U : Set ℂ) : Supported U where
  f := Diffeomorph.refl _ _ _
  carrier := ∅
  compact := isCompact_empty
  inside := empty_subset _
  outside := by intro x hx; rfl
  outside_inv := by intro x hx; rfl

def Supported.mono {U V : Set ℂ} (F : Supported U) (h : U ⊆ V) : Supported V :=
  { F with inside := F.inside.trans h }

def Supported.trans {U : Set ℂ} (F G : Supported U) : Supported U where
  f := F.f.trans G.f
  carrier := F.carrier ∪ G.carrier
  compact := F.compact.union G.compact
  inside := union_subset F.inside G.inside
  outside := by
    intro x hx
    change G.f (F.f x) = x
    rw [F.outside (not_or.mp hx).1]
    exact G.outside (not_or.mp hx).2
  outside_inv := by
    intro x hx
    change F.f.symm (G.f.symm x) = x
    rw [G.outside_inv (not_or.mp hx).2]
    exact F.outside_inv (not_or.mp hx).1

def Supported.symm {U : Set ℂ} (F : Supported U) : Supported U where
  f := F.f.symm
  carrier := F.carrier
  compact := F.compact
  inside := F.inside
  outside := F.outside_inv
  outside_inv := F.outside

theorem TranslationGerm.refl (p : ℂ) :
    TranslationGerm (Diffeomorph.refl _ _ _) p p := Eventually.of_forall (fun _ => rfl)

theorem TranslationGerm.trans {f g : Diff} {p q r : ℂ}
    (h : TranslationGerm f p q) (k : TranslationGerm g q r) :
    TranslationGerm (f.trans g) p r := by
  filter_upwards [h, k] with u hu ku
  change g (f (p + u)) = r + u
  rw [hu, ku]

theorem TranslationGerm.symm {f : Diff} {p q : ℂ}
    (h : TranslationGerm f p q) : TranslationGerm f.symm q p := by
  filter_upwards [h] with u hu
  rw [← hu, f.symm_apply_apply]

theorem Supported.fixed_germ {U : Set ℂ} (F : Supported U) {c : ℂ}
    (hc : c ∉ F.carrier) : TranslationGerm F.f c c := by
  have hn : F.carrierᶜ ∈ 𝓝 (c + (0 : ℂ)) := by
    simpa using F.compact.isClosed.isOpen_compl.mem_nhds hc
  have he := (continuous_const.add continuous_id).continuousAt.tendsto.eventually hn
  filter_upwards [he] with u hu
  exact F.outside hu

/-- The trace estimate is proved internally; the supplier is a genuine smooth flow. -/
theorem local_translation {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.ball x δ,
      ∃ F : Supported U, TranslationGerm F.f x y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r / 4, by linarith, ?_⟩
  intro y hy
  have hδ : 0 < r / 4 := by linarith
  have hv : ‖y - x‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall x (r / 4),
      z + t • (y - x) ∈ U := by
    intro t ht z hz
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hz' : ‖z - x‖ ≤ r / 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have he : z + t • (y - x) - x = (z - x) + t • (y - x) := by abel
    rw [he]
    calc
      ‖(z - x) + t • (y - x)‖ ≤ ‖z - x‖ + ‖t • (y - x)‖ := norm_add_le _ _
      _ ≤ r / 4 + ‖y - x‖ := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ < r := by linarith
  obtain ⟨H, _, _, _, hmove, _, J, hJ, hJU, hout⟩ :=
    Diffeomorph.exists_isotopy_translation_in_open
      (isCompact_closedBall x (r / 4)) hU (y - x) ht
  refine ⟨⟨H 1, J, hJ, hJU, (hout 1).1, (hout 1).2⟩, ?_⟩
  have he : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ Metric.ball 0 (r / 4) :=
    Metric.ball_mem_nhds _ hδ
  filter_upwards [he] with u hu
  have hu' : x + u ∈ Metric.closedBall x (r / 4) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      (le_of_lt (show ‖u‖ < r / 4 by simpa using hu))
  rw [hmove 1 ⟨by norm_num, le_rfl⟩ (x + u) hu', one_smul]
  abel

/-- Open-and-closed reachability retains compact support and exact translation germs. -/
theorem connected_translation {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ F : Supported U, TranslationGerm F.f p q := by
  let A : Set ℂ := {x | x ∈ U ∧ ∃ F : Supported U, TranslationGerm F.f p x}
  have hA : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, F, hF⟩
    obtain ⟨δ, hδ, hlocal⟩ := local_translation hU hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro y hy
    obtain ⟨G, hG⟩ := hlocal y (Metric.ball_subset_ball (min_le_left _ _) hy)
    have hyU : y ∈ U := hεU (Metric.ball_subset_ball (min_le_right _ _) hy)
    exact ⟨hyU, F.trans G, hF.trans hG⟩
  have hB : IsOpen (U \ A) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hxA⟩
    obtain ⟨δ, hδ, hlocal⟩ := local_translation hU hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro y hy
    have hyδ : y ∈ Metric.ball x δ := Metric.ball_subset_ball (min_le_left _ _) hy
    refine ⟨hεU (Metric.ball_subset_ball (min_le_right _ _) hy), ?_⟩
    rintro ⟨_, G, hG⟩
    obtain ⟨F, hF⟩ := hlocal y hyδ
    exact hxA ⟨hx, G.trans F.symm, hG.trans hF.symm⟩
  have hpA : p ∈ A := ⟨hp, Supported.refl U, TranslationGerm.refl p⟩
  have hs : U ⊆ A := hc.subset_left_of_subset_union hA hB disjoint_sdiff_right
    (fun x hx => by by_cases ha : x ∈ A; exact Or.inl ha; exact Or.inr ⟨hx, ha⟩)
    ⟨p, hp, hpA⟩
  exact (hs hq).2
end Poincare4D.ActualFiniteRoundRoomTransport
