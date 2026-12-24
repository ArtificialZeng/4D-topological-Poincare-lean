import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3Helpers4D
import Mathlib.Topology.Connected.Clopen

set_option maxSynthPendingDepth 3

noncomputable section


/-! Point motion by smooth plane diffeomorphisms supported in an arbitrary
open connected region. Unlike the basic ball lemma, this retains clearance
from closed collar obstacles of an attaching sphere. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private lemma step3_ball_infinite (c : Euc 2) {R : ℝ} (hR : 0 < R) :
    (Metric.ball c R).Infinite := by
  let line : ℝ → Euc 2 := fun t => c + WithLp.toLp 2 ![t,(0:ℝ)]
  have hinj : Function.Injective line := by
    intro s t h
    have h' := add_left_cancel (show c + WithLp.toLp 2 ![s,(0:ℝ)] =
      c + WithLp.toLp 2 ![t,(0:ℝ)] from h)
    exact congrArg (fun z : Euc 2 => z 0) h'
  apply ((Set.Ioo_infinite hR).image hinj.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  rw [Metric.mem_ball,dist_eq_norm]
  change ‖c + (WithLp.toLp 2 ![t,(0:ℝ)] : Euc 2) - c‖ < R
  rw [add_sub_cancel_left]
  have hnorm : ‖(WithLp.toLp 2 ![t,(0:ℝ)] : Euc 2)‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs,abs_of_pos ht.1,Real.sqrt_sq ht.1.le]
  rw [hnorm]; exact ht.2

lemma step3_open_nonempty_infinite {U : Set (Euc 2)} (hU : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨R,hR,hRin⟩ := Metric.isOpen_iff.mp hU c hc
  exact (step3_ball_infinite c hR).mono hRin

/-- A single point can be moved anywhere in an open connected plane region,
fixing a finite protected subset and every point outside the region. -/
theorem exists_euc2_diffeo_move_point_openRegion_step3
    {U F : Set (Euc 2)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hF : F.Finite) {a b : Euc 2} (ha : a ∈ U) (hb : b ∈ U)
    (haF : a ∉ F) (hbF : b ∉ F) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      Φ a = b ∧ (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
  classical
  let Rel : Euc 2 → Euc 2 → Prop := fun x y =>
    ∃ Φ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      Φ x = y ∧ (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u)
  have hrefl (x : Euc 2) : Rel x x := ⟨Homeomorph.refl _,contDiff_id,contDiff_id,rfl,
    fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  have htrans {x y z : Euc 2} (hxy : Rel x y) (hyz : Rel y z) : Rel x z := by
    obtain ⟨e,hcd,hcd',hxy,hf,ho⟩ := hxy
    obtain ⟨g,hgd,hgd',hyz,hgf,hgo⟩ := hyz
    refine ⟨e.trans g,hgd.comp hcd,hcd'.comp hgd',?_,?_,?_⟩
    · change g (e x) = z; rw [hxy,hyz]
    · intro u hu
      change g (e u) = u ∧ e.symm (g.symm u) = u
      rw [(hf u hu).1,(hgf u hu).1,(hgf u hu).2,(hf u hu).2]
      exact ⟨rfl,rfl⟩
    · intro u hu
      change g (e u) = u ∧ e.symm (g.symm u) = u
      rw [(ho u hu).1,(hgo u hu).1,(hgo u hu).2,(ho u hu).2]
      exact ⟨rfl,rfl⟩
  have hlocal (c : Euc 2) (r : ℝ) (hr : 0 < r) (hB : Metric.ball c r ⊆ U)
      {x y : Euc 2} (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r)
      (hxF : x ∉ F) (hyF : y ∉ F) : Rel x y := by
    let E : Euc 2 ≃ₜ Euc 2 := Homeomorph.addRight c
    have hs (z : Euc 2) : E.symm z = z - c := rfl
    have hE : ContDiff ℝ ∞ E := contDiff_id.add contDiff_const
    have hE' : ContDiff ℝ ∞ E.symm := contDiff_id.sub contDiff_const
    let F' := E.symm '' F
    have hx' : E.symm x ∈ Metric.ball (0 : Euc 2) r := by
      simpa [hs,Metric.mem_ball,dist_eq_norm] using hx
    have hy' : E.symm y ∈ Metric.ball (0 : Euc 2) r := by
      simpa [hs,Metric.mem_ball,dist_eq_norm] using hy
    have hxF' : E.symm x ∉ F' := by
      rintro ⟨z,hz,he⟩; exact hxF (E.symm.injective he ▸ hz)
    have hyF' : E.symm y ∉ F' := by
      rintro ⟨z,hz,he⟩; exact hyF (E.symm.injective he ▸ hz)
    obtain ⟨e,hcd,hcd',hxy,hf,ho⟩ :=
      exists_euc2_diffeo_move_one_point hr (hF.image E.symm) hx' hy' hxF' hyF'
    refine ⟨(E.symm.trans e).trans E,hE.comp (hcd.comp hE'),hE.comp (hcd'.comp hE'),?_,?_,?_⟩
    · change E (e (E.symm x)) = y
      rw [hxy,E.apply_symm_apply]
    · intro u hu
      have hf' := hf (E.symm u) ⟨u,hu,rfl⟩
      change E (e (E.symm u)) = u ∧ E (e.symm (E.symm u)) = u
      rw [hf'.1,hf'.2,E.apply_symm_apply]
      exact ⟨rfl,rfl⟩
    · intro u hu
      have ho' : E.symm u ∉ Metric.ball (0 : Euc 2) r := by
        intro h
        exact hu (hB (by simpa [hs,Metric.mem_ball,dist_eq_norm] using h))
      change E (e (E.symm u)) = u ∧ E (e.symm (E.symm u)) = u
      rw [(ho _ ho').1,(ho _ ho').2,E.apply_symm_apply]
      exact ⟨rfl,rfl⟩
  let Good := {q : Euc 2 | Rel a q}
  let BallData := {p : Euc 2 × ℝ // 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ U}
  let V := ⋃ p : {p : BallData // ((Metric.ball p.1.1 p.1.2 \ F) ∩ Good).Nonempty}, Metric.ball p.1.1.1 p.1.1.2
  let W := ⋃ p : {p : BallData // ((Metric.ball p.1.1 p.1.2 \ F) ∩ Goodᶜ).Nonempty}, Metric.ball p.1.1.1 p.1.1.2
  have hVo : IsOpen V := isOpen_iUnion fun _ => isOpen_ball
  have hWo : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hVp (x : Euc 2) (hx : x ∈ V) (hxF : x ∉ F) : Rel a x := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,hgood⟩ := p.2
    exact htrans hgood (hlocal _ _ p.1.2.1 p.1.2.2 hz.1 hp hz.2 hxF)
  have hWn (x : Euc 2) (hx : x ∈ W) (hxF : x ∉ F) : ¬ Rel a x := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,hbad⟩ := p.2
    exact fun h => hbad (htrans h (hlocal _ _ p.1.2.1 p.1.2.2 hp hz.1 hxF hz.2))
  have hcover : U ⊆ V ∪ W := by
    intro x hx
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU x hx
    let p : BallData := ⟨(x,r),hr,hrU⟩
    obtain ⟨z,hz,hzF⟩ := ((step3_ball_infinite x hr).sdiff hF).nonempty
    by_cases hg : Rel a z
    · exact Or.inl (mem_iUnion.mpr ⟨⟨p,⟨z,⟨hz,hzF⟩,hg⟩⟩,mem_ball_self hr⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨p,⟨z,⟨hz,hzF⟩,hg⟩⟩,mem_ball_self hr⟩)
  have hVW : U ∩ (V ∩ W) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxU,hxV,hxW⟩
    obtain ⟨z,hz,hzF⟩ := ((step3_open_nonempty_infinite (hVo.inter hWo) ⟨x,hxV,hxW⟩).sdiff hF).nonempty
    exact hWn z hz.2 hzF (hVp z hz.1 hzF)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn) V W hVo hWo hcover hVW with h | h
  · exact hVp b (h hb) hbF
  · exact False.elim (hWn a (h ha) haF (hrefl a))

/-- A diffeomorphism, fixing the complement of an open set, sends the set
onto itself. -/
lemma step3_homeomorph_mem_open_of_fixedOutside {U : Set (Euc 2)}
    (e : Euc 2 ≃ₜ Euc 2) (he : ∀ x, x ∉ U → e x = x) {u : Euc 2} :
    e u ∈ U ↔ u ∈ U := by
  constructor
  · intro h
    by_contra hu
    exact hu (by simpa only [he u hu] using h)
  · intro hu
    by_contra h
    have h' : e (e u) = e u := he (e u) h
    have hh : e u = u := e.injective h'
    exact h (by simpa only [hh] using hu)

/-- Simultaneous finite endpoint motion within an open connected planar region. -/
theorem exists_euc2_diffeo_moving_finite_points_openRegion_step3
    {U : Set (Euc 2)} (hU : IsOpen U) (hconn : IsPreconnected U) (hUne : U.Nonempty)
    {F : Set (Euc 2)} (hF : F.Finite)
    {N : ℕ} (p q : Fin N → Euc 2)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp_ball : ∀ k, p k ∈ U)
    (hq_ball : ∀ k, q k ∈ U)
    (hp_F : ∀ k, p k ∉ F) (hq_F : ∀ k, q k ∉ F) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ k, Φ (p k) = q k) ∧
      (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
  -- Helper: move `p` to `t` when `Disjoint (Set.range p) (Set.range t)`!
  have hmove_disj : ∀ (a b : Fin N → Euc 2),
      Function.Injective a → Function.Injective b →
      (∀ k, a k ∈ U) → (∀ k, b k ∈ U) →
      (∀ k, a k ∉ F) → (∀ k, b k ∉ F) →
      Disjoint (Set.range a) (Set.range b) →
      ∃ Φ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ k, Φ (a k) = b k) ∧
        (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
        (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
    intro a b ha_inj hb_inj ha_B hb_B ha_F hb_F hab_disj
    have hind : ∀ m : ℕ, m ≤ N →
        ∃ Φ : Euc 2 ≃ₜ Euc 2,
          ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
          (∀ k : Fin N, k.1 < m → Φ (a k) = b k) ∧
          (∀ k : Fin N, m ≤ k.1 → Φ (a k) = a k) ∧
          (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
          (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      | succ m ih =>
        intro hm
        obtain ⟨Φ₁, h1cd, h1scd, h1lt, h1ge, h1F, h1out⟩ := ih (Nat.le_of_succ_le hm)
        let k₀ : Fin N := ⟨m, hm⟩
        let F_step : Set (Euc 2) :=
          F ∪ (fun k : {k : Fin N // k.1 < m} => b k.1) '' Set.univ ∪
            (fun k : {k : Fin N // m < k.1} => a k.1) '' Set.univ
        have hFstep_fin : F_step.Finite :=
          (hF.union (Set.finite_univ.image _)).union (Set.finite_univ.image _)
        have hak₀_not : a k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact ha_F k₀ h
          · exact Set.disjoint_left.mp hab_disj ⟨k₀, rfl⟩ ⟨k, heq⟩
          · have : k = k₀ := ha_inj heq; subst this; exact lt_irrefl m hk
        have hbk₀_not : b k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact hb_F k₀ h
          · have : k = k₀ := hb_inj heq; subst this; exact lt_irrefl m hk
          · exact Set.disjoint_left.mp hab_disj ⟨k, heq⟩ ⟨k₀, rfl⟩
        obtain ⟨Ψ, h2cd, h2scd, h2ab, h2F, h2out⟩ :=
          exists_euc2_diffeo_move_point_openRegion_step3 hU hconn hFstep_fin (ha_B k₀) (hb_B k₀) hak₀_not hbk₀_not
        refine ⟨Φ₁.trans Ψ, h2cd.comp h1cd, h1scd.comp h2scd, ?_, ?_, ?_, ?_⟩
        · intro k hk
          change Ψ (Φ₁ (a k)) = b k
          by_cases hkm : k.1 < m
          · rw [h1lt k hkm]
            exact (h2F (b k) (Or.inl (Or.inr ⟨⟨k, hkm⟩, trivial, rfl⟩))).1
          · have hkeq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega)
            rw [hkeq, h1ge k₀ le_rfl, h2ab]
        · intro k hk
          change Ψ (Φ₁ (a k)) = a k
          have hgt : m < k.1 := by omega
          rw [h1ge k (by omega)]
          exact (h2F (a k) (Or.inr ⟨⟨k, hgt⟩, trivial, rfl⟩)).1
        · intro u hu
          have h1 := h1F u hu
          have h2 := h2F u (Or.inl (Or.inl hu))
          exact ⟨by change Ψ (Φ₁ u) = u; rw [h1.1, h2.1],
                 by change Φ₁.symm (Ψ.symm u) = u; rw [h2.2, h1.2]⟩
        · intro u hu
          have h1 := h1out u hu
          have h2 := h2out u hu
          exact ⟨by change Ψ (Φ₁ u) = u; rw [h1.1, h2.1],
                 by change Φ₁.symm (Ψ.symm u) = u; rw [h2.2, h1.2]⟩
    obtain ⟨Φ, hcd, hscd, hlt, _, hF', hout⟩ := hind N le_rfl
    exact ⟨Φ, hcd, hscd, fun k => hlt k k.2, hF', hout⟩
  -- Pick `N` fresh auxiliary points `t : Fin N → ball 0 R` disjoint from `F ∪ range p ∪ range q`!
  let Avoid : Set (Euc 2) := F ∪ Set.range p ∪ Set.range q
  have hAvoid_fin : Avoid.Finite := (hF.union (Set.finite_range p)).union (Set.finite_range q)
  have haux : ∃ t : Fin N → Euc 2, Function.Injective t ∧
      (∀ k, t k ∈ U) ∧ (∀ k, t k ∉ Avoid) := by
    have hinf : (U \ Avoid).Infinite := (step3_open_nonempty_infinite hU hUne).sdiff hAvoid_fin
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq N
    let eS := S.equivFinOfCardEq hS_card
    refine ⟨fun k => (eS.symm k).1, fun k₁ k₂ h => eS.symm.injective (Subtype.ext h),
      fun k => (hS_sub (eS.symm k).2).1, fun k => (hS_sub (eS.symm k).2).2⟩
  obtain ⟨t, ht_inj, ht_B, ht_av⟩ := haux
  obtain ⟨Φ₁, h1cd, h1scd, h1pt, h1F, h1out⟩ :=
    hmove_disj p t hp_inj ht_inj hp_ball ht_B hp_F (fun k h => ht_av k (Or.inl (Or.inl h)))
      (Set.disjoint_left.mpr fun _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ht_av k₂ (Or.inl (Or.inr ⟨k₁, hk₁.trans hk₂.symm⟩)))
  obtain ⟨Φ₂, h2cd, h2scd, h2tq, h2F, h2out⟩ :=
    hmove_disj t q ht_inj hq_inj ht_B hq_ball (fun k h => ht_av k (Or.inl (Or.inl h))) hq_F
      (Set.disjoint_left.mpr fun _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ht_av k₁ (Or.inr ⟨k₂, hk₂.trans hk₁.symm⟩))
  refine ⟨Φ₁.trans Φ₂, h2cd.comp h1cd, h1scd.comp h2scd,
    fun k => by change Φ₂ (Φ₁ (p k)) = q k; rw [h1pt k, h2tq k],
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1F u hu).1, (h2F u hu).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2F u hu).2, (h1F u hu).2]⟩,
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1out u hu).1, (h2out u hu).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2out u hu).2, (h1out u hu).2]⟩⟩


/-- Disjoint horizontal strips mapped into any open connected planar region,
with finite additional point exclusions. -/
theorem exists_pairwiseDisjoint_arcs_in_openRegion_step3 {m : ℕ}
    {U F : Set (Euc 2)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hUne : U.Nonempty) (hF : F.Finite) (x : Fin m → Bool → Euc 2)
    (hx : ∀ k b, x k b ∈ U \ F)
    (hinj : Function.Injective (fun q : Fin m × Bool => x q.1 q.2)) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc : Fin m → ℝ) (δ : ℝ),
      0 < δ ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ k b, Ψ (WithLp.toLp 2 ![(if b then (1/4:ℝ) else -(1/4)),y_arc k]) = x k b) ∧
      (∀ k u, |u 0| ≤ 1/4+δ → |u 1-y_arc k| ≤ δ → Ψ u ∈ U \ F) ∧
      (∀ k l, k ≠ l → 2*δ < |y_arc k-y_arc l|) := by
  classical
  let y_arc : Fin m → ℝ := fun k => -(1 / 4 : ℝ) + ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1))
  let δ : ℝ := 1 / (8 * ((m : ℝ) + 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hy_bound : ∀ k : Fin m, |y_arc k| < 1 / 4 := fun k => by
    dsimp only [y_arc]
    rw [abs_lt]
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
    have hlo : 0 < ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by positivity
    have hhi : ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  have hy_sep : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → 2 * δ < |y_arc k₁ - y_arc k₂| := by
    intro k₁ k₂ hne
    have hsub : y_arc k₁ - y_arc k₂ = ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (2 * ((m : ℝ) + 1)) := by
      dsimp only [y_arc]; ring
    rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
    have hge1 : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
      have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with h | h
      · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    dsimp only [δ]
    have hlt : 2 * (1 / (8 * ((m : ℝ) + 1))) < 1 / (2 * ((m : ℝ) + 1)) := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right hge1 (by positivity))
  obtain ⟨c,hc⟩ := ((step3_open_nonempty_infinite hU hUne).sdiff hF).nonempty
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.sdiff hF.isClosed) c hc
  let E : Euc 2 ≃ₜ Euc 2 := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight c)
  have hEcd : ContDiff ℝ ∞ E := (contDiff_id.const_smul r).add contDiff_const
  have hEcd' : ContDiff ℝ ∞ E.symm := by
    change ContDiff ℝ ∞ (fun u : Euc 2 => r⁻¹ • (u-c))
    exact (contDiff_id.sub contDiff_const).const_smul _
  have hEball {u : Euc 2} (hu : ‖u‖ < 1) : E u ∈ U \ F := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖r • u + c - c‖ < r
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith
  have hδle : δ ≤ 1/8 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hrectnorm (k : Fin m) (u : Euc 2) (h0 : |u 0| ≤ 1/4+δ)
      (h1 : |u 1-y_arc k| ≤ δ) : ‖u‖ < 1 := by
    have h0' : |u 0| ≤ 3/8 := by linarith
    have h1' : |u 1| ≤ 3/8 := by
      calc |u 1| = |(u 1-y_arc k)+y_arc k| := by ring_nf
        _ ≤ |u 1-y_arc k|+|y_arc k| := abs_add_le _ _
        _ ≤ 3/8 := by linarith [hy_bound k]
    have hh := (abs_le.mp h0'); have hh' := (abs_le.mp h1')
    have hsq : ‖u‖^2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [Real.norm_eq_abs,sq_abs]
      nlinarith [mul_nonneg (show 0≤u 0+3/8 by linarith) (show 0≤3/8-u 0 by linarith),
        mul_nonneg (show 0≤u 1+3/8 by linarith) (show 0≤3/8-u 1 by linarith)]
    nlinarith [norm_nonneg u]
  let p : Fin m × Bool → Euc 2 := fun q => WithLp.toLp 2 ![(if q.2 then (1/4:ℝ) else -(1/4)),y_arc q.1]
  have hp : Function.Injective p := by
    rintro ⟨k,b⟩ ⟨l,d⟩ h
    have h0 := congrArg (fun u : Euc 2 => u 0) h
    have h1 := congrArg (fun u : Euc 2 => u 1) h
    have hkl : k=l := by
      by_contra hn
      have hh := hy_sep k l hn
      change y_arc k = y_arc l at h1
      rw [h1,sub_self,abs_zero] at hh
      linarith
    have hbd : b=d := by
      cases b <;> cases d <;> simp [p] at h0 ⊢ <;> norm_num at h0
    exact Prod.ext hkl hbd
  have hp_in (q : Fin m × Bool) : E (p q) ∈ U \ F := by
    apply hEball (hrectnorm q.1 _ ?_ ?_)
    · rcases q with ⟨k,b⟩; cases b <;> simp [p,abs_of_nonneg] <;> linarith
    · change |y_arc q.1-y_arc q.1| ≤ δ; rw [sub_self,abs_zero]; exact hδ_pos.le
  let N := Fintype.card (Fin m × Bool)
  let i : Fin N ≃ Fin m × Bool := (Fintype.equivFin _).symm
  obtain ⟨Φ,hΦ,hΦ',heq,hfix,hout⟩ :=
    exists_euc2_diffeo_moving_finite_points_openRegion_step3 hU hconn hUne hF
      (fun j => E (p (i j))) (fun j => x (i j).1 (i j).2)
      (E.injective.comp (hp.comp i.injective)) (hinj.comp i.injective)
      (fun j => (hp_in (i j)).1) (fun j => (hx _ _).1)
      (fun j => (hp_in (i j)).2) (fun j => (hx _ _).2)
  refine ⟨E.trans Φ,y_arc,δ,hδ_pos,hΦ.comp hEcd,hEcd'.comp hΦ',?_,?_,hy_sep⟩
  · intro k b
    have h := heq (i.symm (k,b))
    simpa [p] using h
  · intro k u h0 h1
    have hu := hEball (hrectnorm k u h0 h1)
    change Φ (E u) ∈ U \ F
    refine ⟨(step3_homeomorph_mem_open_of_fixedOutside Φ (fun u hu => (hout u hu).1)).mpr hu.1,?_⟩
    intro hFmem
    exact hu.2 (by rw [← (hfix _ hFmem).2,Φ.symm_apply_apply] at hFmem; exact hFmem)

#print axioms exists_euc2_diffeo_move_point_openRegion_step3
#print axioms exists_euc2_diffeo_moving_finite_points_openRegion_step3
#print axioms exists_pairwiseDisjoint_arcs_in_openRegion_step3

end Poincare4DModern.Outer
