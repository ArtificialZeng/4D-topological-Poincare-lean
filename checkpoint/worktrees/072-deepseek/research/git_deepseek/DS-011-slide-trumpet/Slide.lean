import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# DS-011 (proposed): the axial slide, model layer

The slide tapers a reparametrisation `f` of the axis into the identity on the transverse radius:

`slideFun f r p = ((1 - c) * f p.1 + c * p.1, p.2)` with `c = min 1 (‖p.2‖ / r)`.

It fixes everything outside `Icc a b ×ˢ closedBall 0 r`, maps the axis `(s,0)` to `(f s, 0)`, and is
a homeomorphism of `ℝ × E3`.  This is a model-level building block for the local-to-global tube
assembly; it makes no manifold or tube claim.
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

/-- The axial slide with taper radius `r`. -/
def slideFun (f : ℝ → ℝ) (r : ℝ) (p : Model) : Model :=
  ((1 - min 1 (‖p.2‖ / r)) * f p.1 + min 1 (‖p.2‖ / r) * p.1, p.2)

/-- The scalar taper. -/
def taper (r t : ℝ) : ℝ := min 1 (t / r)

theorem taper_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ taper r t := by
  unfold taper
  positivity

theorem taper_le_one (r t : ℝ) : taper r t ≤ 1 := by
  unfold taper
  exact min_le_left _ _

theorem taper_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : taper r t = 1 := by
  unfold taper
  rw [min_eq_left]
  rw [le_div_iff₀ hr]
  linarith

/-- The one-variable interpolation `(1-c)·f + c·id`. -/
def fiberFun (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ := (1 - c) * f x + c * x

theorem fiberFun_strictMono {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : StrictMono f) : StrictMono (fiberFun f c) := by
  intro x y hxy
  by_cases hc : c = 1
  · subst hc
    simpa [fiberFun] using hxy
  · have hc1' : c < 1 := lt_of_le_of_ne hc1 hc
    have h1 : (1 - c) * f x < (1 - c) * f y := by
      have hpos : 0 < 1 - c := by linarith
      exact mul_lt_mul_of_pos_left (hf hxy) hpos
    have h2 : c * x ≤ c * y := mul_le_mul_of_nonneg_left (le_of_lt hxy) hc0
    show (1 - c) * f x + c * x < (1 - c) * f y + c * y
    linarith [h1, h2]

theorem fiberFun_continuous {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fiberFun f c) := by
  unfold fiberFun
  fun_prop

end DSTubeModel

namespace DSTubeModel

open Filter

/-- Pointwise lower bound: a convex combination is at least the minimum of its parts. -/
theorem fiberFun_ge_min {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    min (f x) x ≤ fiberFun f c x := by
  have h1 : (1 - c) * min (f x) x ≤ (1 - c) * f x :=
    mul_le_mul_of_nonneg_left (min_le_left (f x) x) (by linarith)
  have h2 : c * min (f x) x ≤ c * x :=
    mul_le_mul_of_nonneg_left (min_le_right (f x) x) hc0
  have hsum : (1 - c) * min (f x) x + c * min (f x) x ≤ fiberFun f c x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * min (f x) x + c * min (f x) x = min (f x) x by ring] at hsum

/-- Pointwise upper bound: a convex combination is at most the maximum of its parts. -/
theorem fiberFun_le_max {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberFun f c x ≤ max (f x) x := by
  have h1 : (1 - c) * f x ≤ (1 - c) * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_left (f x) x) (by linarith)
  have h2 : c * x ≤ c * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_right (f x) x) hc0
  have hsum : fiberFun f c x ≤ (1 - c) * max (f x) x + c * max (f x) x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * max (f x) x + c * max (f x) x = max (f x) x by ring] at hsum

/-- The interpolated map tends to `+∞` (resp. `-∞`) at `+∞` (resp. `-∞`). -/
theorem fiberFun_tendsto_atTop {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hftop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atBot) :
    Tendsto (fiberFun f c) atTop atTop ∧ Tendsto (fiberFun f c) atBot atBot := by
  constructor
  · refine (Filter.tendsto_atTop (f := atTop) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atTop, A ≤ f x := hftop.eventually (eventually_ge_atTop A)
    have h2 : ∀ᶠ x : ℝ in atTop, A ≤ x := eventually_ge_atTop A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (le_min hx1 hx2) (fiberFun_ge_min hc0 hc1 x)
  · refine (Filter.tendsto_atBot (f := atBot) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atBot, f x ≤ A := hbot.eventually (eventually_le_atBot A)
    have h2 : ∀ᶠ x : ℝ in atBot, x ≤ A := eventually_le_atBot A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (fiberFun_le_max hc0 hc1 x) (max_le hx1 hx2)

/-- The interpolated map is surjective when `f` is a real order isomorphism. -/
theorem fiberFun_surjective (f : ℝ ≃o ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Surjective (fiberFun f c) := by
  intro y
  obtain ⟨htop, hbot⟩ := fiberFun_tendsto_atTop hc0 hc1
    (OrderIso.tendsto_atTop f) (OrderIso.tendsto_atBot f)
  obtain ⟨b, hb⟩ : ∃ b, y < fiberFun f c b :=
    (htop.eventually (eventually_gt_atTop y)).exists
  obtain ⟨a, ha⟩ : ∃ a, fiberFun f c a < y :=
    (hbot.eventually (eventually_lt_atBot y)).exists
  have hle : a ≤ b := by
    by_contra h
    push_neg at h
    have hmono : fiberFun f c b ≤ fiberFun f c a :=
      (fiberFun_strictMono hc0 hc1 f.strictMono).monotone (le_of_lt h)
    linarith
  have hcont : Continuous (fiberFun f c) := fiberFun_continuous f.continuous c
  have hmem : y ∈ Set.Icc (fiberFun f c a) (fiberFun f c b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hcont hmem
  exact ⟨x, hx⟩

/-- The interpolated map as a homeomorphism of `ℝ`. -/
noncomputable def fiberHomeo (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fiberFun f c) (fiberFun_strictMono hc0 hc1 f.strictMono)
    (fiberFun_surjective f hc0 hc1)).toHomeomorph

theorem fiberHomeo_apply (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberHomeo f c hc0 hc1 x = fiberFun f c x := rfl

end DSTubeModel

namespace DSTubeModel

/-- Pointwise form of the slide: fiber at `‖p.2‖`. -/
theorem slideFun_eq (f : ℝ → ℝ) (r : ℝ) (p : Model) :
    slideFun f r p = (fiberFun f (taper r ‖p.2‖) p.1, p.2) := by
  unfold slideFun fiberFun taper
  rfl

/-- Joint continuity of the interpolated map. -/
theorem continuous_fiberFun_joint {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun q : ℝ × ℝ => fiberFun f q.1 q.2) := by
  unfold fiberFun
  exact ((continuous_const.sub continuous_fst).mul (hf.comp continuous_snd)).add
    (continuous_fst.mul continuous_snd)

/-- The slide is a homeomorphism of the model when `f` is a real order isomorphism fixing the axis
outside `[a,b]`; it moves nothing outside `[a,b] × closedBall 0 r`. -/
theorem exists_slide (f : ℝ ≃o ℝ) {a b r : ℝ} (hr : 0 < r)
    (hf : ∀ s ∉ Set.Icc a b, f s = s) :
    ∃ σ : Model ≃ₜ Model, ⇑σ = slideFun f r ∧ (∀ s, σ (s, 0) = (f s, 0)) ∧
      ∀ p ∉ Set.Icc a b ×ˢ Metric.closedBall (0 : E3) r, σ p = p := by
  classical
  have hc_mem : ∀ t : ℝ, 0 ≤ t → 0 ≤ taper r t ∧ taper r t ≤ 1 :=
    fun t ht => ⟨taper_nonneg hr ht, taper_le_one r t⟩
  have htaper_cont : Continuous fun p : Model => taper r ‖p.2‖ := by
    unfold taper
    fun_prop
  -- injectivity
  have hinj : Function.Injective (slideFun f r) := by
    intro p q hpq
    have hpq' := hpq
    rw [slideFun_eq f r p, slideFun_eq f r q] at hpq'
    have hpair := (Prod.mk.injEq _ _ _ _).mp hpq'
    have h2 : p.2 = q.2 := hpair.2
    have h1 : fiberFun f (taper r ‖p.2‖) p.1 = fiberFun f (taper r ‖q.2‖) q.1 := hpair.1
    rw [h2] at h1
    have hx : p.1 = q.1 :=
      (fiberFun_strictMono (hc_mem ‖q.2‖ (norm_nonneg q.2)).1 (hc_mem ‖q.2‖ (norm_nonneg q.2)).2 f.strictMono).injective h1
    exact Prod.ext hx h2
  -- surjectivity
  have hsurj : Function.Surjective (slideFun f r) := by
    rintro ⟨y, z⟩
    refine ⟨((fiberHomeo f (taper r ‖z‖) (hc_mem ‖z‖ (norm_nonneg z)).1 (hc_mem ‖z‖ (norm_nonneg z)).2).symm y, z), ?_⟩
    rw [slideFun_eq]
    exact Prod.ext ((fiberHomeo f (taper r ‖z‖) (hc_mem ‖z‖ (norm_nonneg z)).1 (hc_mem ‖z‖ (norm_nonneg z)).2).apply_symm_apply y) rfl
  -- continuity
  have hcont : Continuous (slideFun f r) := by
    have hjoint : Continuous fun p : Model => fiberFun f (taper r ‖p.2‖) p.1 :=
      (continuous_fiberFun_joint f.continuous).comp
        (htaper_cont.prodMk continuous_fst)
    have hpair : Continuous fun p : Model => (fiberFun f (taper r ‖p.2‖) p.1, p.2) :=
      hjoint.prodMk continuous_snd
    rw [show slideFun f r = fun p : Model => (fiberFun f (taper r ‖p.2‖) p.1, p.2) from
      funext (fun p => slideFun_eq f r p)]
    exact hpair
  -- properness: the preimage of a compact set is closed and bounded
  have hproper : IsProperMap (slideFun f r) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, ?_⟩
    intro K hK
    have hclosed : IsClosed ((slideFun f r) ⁻¹' K) := hK.isClosed.preimage hcont
    obtain ⟨My, hMy⟩ : ∃ My, ∀ y ∈ Prod.fst '' K, |y| ≤ My := by
      obtain ⟨R₁, hR₁⟩ :=
        (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image continuous_fst).isBounded
      exact ⟨R₁, fun y hy => by simpa [Real.dist_eq, dist_zero_right] using hR₁ hy⟩
    obtain ⟨Mz, hMz⟩ : ∃ Mz, ∀ z ∈ Prod.snd '' K, ‖z‖ ≤ Mz := by
      obtain ⟨R₂, hR₂⟩ :=
        (isBounded_iff_subset_closedBall (0 : E3)).mp (hK.image continuous_snd).isBounded
      exact ⟨R₂, fun z hz => by simpa [dist_zero_right] using hR₂ hz⟩
    have hbdd : Bornology.IsBounded ((slideFun f r) ⁻¹' K) := by
      rw [isBounded_iff_subset_closedBall (0 : Model)]
      refine ⟨max (max My (max |a| |b|)) Mz + 1, ?_⟩
      intro p hp
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      have hpK : slideFun f r p ∈ K := hp
      have hy : |(slideFun f r p).1| ≤ My :=
        hMy _ ⟨slideFun f r p, hpK, rfl⟩
      have hz : ‖(slideFun f r p).2‖ ≤ Mz :=
        hMz _ ⟨slideFun f r p, hpK, rfl⟩
      have hy' : |fiberFun f (taper r ‖p.2‖) p.1| ≤ My := by
        rwa [slideFun_eq] at hy
      have hz' : ‖p.2‖ ≤ Mz := by rwa [slideFun_eq] at hz
      constructor
      · -- first coordinate
        by_cases hin : p.1 ∈ Set.Icc a b
        · have hab : |p.1| ≤ max |a| |b| := by
            rw [abs_le]
            constructor
            · have hA : |a| ≤ max |a| |b| := le_max_left _ _
              linarith [neg_abs_le a, hin.1, hA]
            · have hB : |b| ≤ max |a| |b| := le_max_right _ _
              linarith [le_abs_self b, hin.2, hB]
          calc ‖p.1‖ = |p.1| := Real.norm_eq_abs p.1
            _ ≤ max |a| |b| := hab
            _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
                have := le_max_right My (max |a| |b|)
                have := le_max_left (max My (max |a| |b|)) Mz
                linarith
        · have hfix : f p.1 = p.1 := hf p.1 hin
          have hff : fiberFun f (taper r ‖p.2‖) p.1 = p.1 := by
            unfold fiberFun
            rw [hfix]
            ring
          have hple : |p.1| ≤ My := by rwa [hff] at hy'
          calc ‖p.1‖ = |p.1| := Real.norm_eq_abs p.1
            _ ≤ My := hple
            _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
                have := le_max_left My (max |a| |b|)
                have := le_max_left (max My (max |a| |b|)) Mz
                linarith
      · calc ‖p.2‖ ≤ Mz := hz'
          _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
              have := le_max_right (max My (max |a| |b|)) Mz
              linarith
    exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  -- a proper map is closed
  have hclosedmap : IsClosedMap (slideFun f r) := hproper.isClosedMap
  -- the equivalence and the continuity of its inverse
  set e : Model ≃ Model := Equiv.ofBijective (slideFun f r) ⟨hinj, hsurj⟩ with he
  have he_apply : ∀ p, e p = slideFun f r p := fun p => rfl
  have hinv_cont : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : e.symm ⁻¹' U = slideFun f r '' U := by
      ext y
      constructor
      · intro hy
        have h := e.apply_symm_apply y
        rw [he_apply (e.symm y)] at h
        exact ⟨e.symm y, hy, h⟩
      · rintro ⟨x, hx, rfl⟩
        show e.symm (e x) ∈ U
        rw [e.symm_apply_apply]
        exact hx
    rw [hpre]
    have hopen_image : slideFun f r '' U = (slideFun f r '' Uᶜ)ᶜ := by
      ext y
      constructor
      · intro hy hc
        obtain ⟨x, hx, hxe⟩ := hy
        obtain ⟨x', hx', hxe'⟩ := hc
        have hxx : x' = x := hinj (hxe'.trans hxe.symm)
        subst hxx
        exact hx' hx
      · intro hy
        obtain ⟨x, hx⟩ := hsurj y
        refine ⟨x, ?_, hx⟩
        by_contra hxU
        exact hy ⟨x, hxU, hx⟩
    rw [hopen_image]
    exact (hclosedmap Uᶜ hU.isClosed_compl).isOpen_compl
  refine ⟨Homeomorph.mk e hcont hinv_cont, ?_, ?_, ?_⟩
  · funext p
    exact he_apply p
  · intro s
    show slideFun f r (s, 0) = (f s, 0)
    rw [slideFun_eq]
    simp only [norm_zero, taper, zero_div, min_eq_right zero_le_one, fiberFun]
    norm_num
  · intro p hp
    show slideFun f r p = p
    rw [slideFun_eq f r p]
    by_cases h1 : p.1 ∈ Set.Icc a b
    · have h2 : p.2 ∉ Metric.closedBall (0 : E3) r := by
        intro h2
        exact hp ⟨h1, h2⟩
      have hz : r ≤ ‖p.2‖ := by
        by_contra h
        push_neg at h
        exact h2 (mem_closedBall_zero_iff.mpr (le_of_lt h))
      rw [taper_eq_one hr hz]
      simp only [fiberFun]
      norm_num
    · have hfix : f p.1 = p.1 := hf p.1 h1
      have : fiberFun f (taper r ‖p.2‖) p.1 = p.1 := by
        unfold fiberFun
        rw [hfix]
        ring
      simp only [this]

end DSTubeModel
