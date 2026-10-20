import ActualBoundaryPsiHRegion

/-!
# E2.7l: the kept part of the source chart, pasted and descended to the torus

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'`. Fix a Hopf region `h : HRegion s`. The kept page part of the
torus model is `Kpage = Hrect ∪ Oreg`:
* `Hrect = [-1/4, 1/4] × [0, 1/2]`;
* `Oreg = [-1/4, 1/4] × [1/2, 1]` minus the corner disk.

* **`gK`**: the Hopf region on `Hrect`, the outside chart (receipt 73) on `Oreg`.
  * `continuousOn_gK`: continuous on `Kpage`.
  * `gK_inj`: injective up to the identification `X ~ X + i` of the two port edges.
  * `image_gK`: its image is exactly `keptPage`.
  * Boundary values: `gK_right`, `gK_left` give the kept strip edges at every height; `gK_corner` gives the outer
    marking.
* **`exists_descend`** (generic): a map continuous on a compact lift region and constant on the fibres of `π`
  descends continuously to `π '' K`.
* **`Gtor h : π '' Kpage → Page s`**: continuous and injective, with range exactly `keptPage`.

Not claimed: the shear `W`, `Λ_n`, the band part, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open TorusCore (π Tor)

variable (s : Bool)

/-! ### The kept page part of the torus model -/

/-- The kept page part of the torus model (one fundamental domain in `Y`). -/
def Kpage : Set ℂ := Hrect ∪ Oreg

theorem isClosed_Hrect : IsClosed Hrect :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

theorem isClosed_Oreg : IsClosed Oreg := OutsideCells.Target.isClosed_closedRect.sdiff isOpen_ball

theorem isCompact_Kpage : IsCompact Kpage := by
  have hb : Bornology.IsBounded Kpage := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
    rintro z (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3, h4⟩, -⟩) <;> rw [mem_closedBall_zero_iff] <;>
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 1 / 4 + 1 := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        _ ≤ 2 := by norm_num
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_Hrect.union isClosed_Oreg) hb

theorem mem_Oreg_of_half {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) : (⟨X, 1 / 2⟩ : ℂ) ∈ Oreg := by
  refine ⟨⟨h1, h2, le_rfl, by norm_num⟩, ?_⟩
  rw [mem_ball, dist_eq_norm, not_lt]
  unfold OutsideCells.Target.c0
  have := Complex.abs_im_le_norm ((⟨X, 1 / 2⟩ : ℂ) - ⟨0, 3 / 4⟩)
  simp only [Complex.sub_im] at this
  norm_num at this ⊢
  linarith

theorem mem_Oreg_of_one {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) : (⟨X, 1⟩ : ℂ) ∈ Oreg := by
  refine ⟨⟨h1, h2, by norm_num, le_rfl⟩, ?_⟩
  rw [mem_ball, dist_eq_norm, not_lt]
  unfold OutsideCells.Target.c0
  have := Complex.abs_im_le_norm ((⟨X, 1⟩ : ℂ) - ⟨0, 3 / 4⟩)
  simp only [Complex.sub_im] at this
  norm_num at this ⊢
  linarith

/-! ### The pasted map -/

open Classical in
/-- **The kept part of the chart**: the Hopf region below `Y = 1/2`, the outside chart above. -/
def gK (h : HRegion s) (w : ℂ) : Page s := if w.im ≤ 1 / 2 then h.f w else oChart s w

theorem gK_H (h : HRegion s) {w : ℂ} (hw : w ∈ Hrect) : gK s h w = h.f w := by
  unfold gK; rw [ite_eq_left hw.2.2.2]

theorem gK_O (h : HRegion s) {w : ℂ} (hw : w ∈ Oreg) : gK s h w = oChart s w := by
  unfold gK
  by_cases him : w.im ≤ 1 / 2
  · rw [ite_eq_left him]
    have h12 : w.im = 1 / 2 := le_antisymm him hw.1.2.2.1
    have hw' : w = ⟨w.re, 1 / 2⟩ := Complex.ext rfl h12
    rw [hw', h.bot hw.1.1 hw.1.2.1, oChart_bot s hw.1.1 hw.1.2.1]
  · rw [ite_eq_right him]

theorem continuousOn_gK (h : HRegion s) : ContinuousOn (gK s h) Kpage :=
  ContinuousOn.union_of_isClosed (h.cont.congr (fun _ hw => gK_H s h hw))
    ((continuousOn_oChart s).congr (fun _ hw => gK_O s h hw)) isClosed_Hrect isClosed_Oreg

/-- The outside chart lands on outside points. -/
theorem oChart_outside {w : ℂ} (hw : w ∈ Oreg) :
    ((oChart s w : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
      range (GlobalSelfPlumbing.outsideInclusion s) := by
  have hm : oChart s w ∈ oChart s '' Oreg := ⟨w, hw, rfl⟩
  rw [image_oChart] at hm
  obtain ⟨z, hz, he⟩ := hm
  rw [← he, basePage_of_mem s hz]
  exact ⟨_, rfl⟩

/-- A Hopf-region point carried onto an outside-chart point. -/
theorem cross_HO (h : HRegion s) {w w' : ℂ} (hw : w ∈ Hrect) (hw' : w' ∈ Oreg) (he : h.f w = oChart s w') :
    w = w' ∨ (w.im = 0 ∧ w' = w + Complex.I) := by
  have hout : ((h.f w : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
      range (GlobalSelfPlumbing.outsideInclusion s) := by rw [he]; exact oChart_outside s hw'
  rcases h.port_edge w hw hout with h0 | h12
  · right
    refine ⟨h0, ?_⟩
    have hw0 : w = ⟨w.re, 0⟩ := Complex.ext rfl h0
    rw [hw0, h.top hw.1 hw.2.1, ← oChart_top s hw.1 hw.2.1] at he
    have := injOn_oChart s (mem_Oreg_of_one hw.1 hw.2.1) hw' he
    rw [← this, hw0]
    apply Complex.ext <;> simp
  · left
    have hw0 : w = ⟨w.re, 1 / 2⟩ := Complex.ext rfl h12
    rw [hw0, h.bot hw.1 hw.2.1, ← oChart_bot s hw.1 hw.2.1] at he
    rw [hw0]
    exact injOn_oChart s (mem_Oreg_of_half hw.1 hw.2.1) hw' he

/-- **Injectivity up to the identification of the two port edges.** -/
theorem gK_inj (h : HRegion s) {w w' : ℂ} (hw : w ∈ Kpage) (hw' : w' ∈ Kpage) (he : gK s h w = gK s h w') :
    w = w' ∨ (w.im = 0 ∧ w' = w + Complex.I) ∨ (w'.im = 0 ∧ w = w' + Complex.I) := by
  rcases hw with hw | hw <;> rcases hw' with hw' | hw'
  · rw [gK_H s h hw, gK_H s h hw'] at he
    exact Or.inl (h.inj hw hw' he)
  · rw [gK_H s h hw, gK_O s h hw'] at he
    rcases cross_HO s h hw hw' he with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rw [gK_O s h hw, gK_H s h hw'] at he
    rcases cross_HO s h hw' hw he.symm with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h1)
  · rw [gK_O s h hw, gK_O s h hw'] at he
    exact Or.inl (injOn_oChart s hw hw' he)

/-- **The image of the kept part is exactly the kept page.** -/
theorem image_gK (h : HRegion s) : gK s h '' Kpage = keptPage s := by
  ext p; constructor
  · rintro ⟨w, hw | hw, rfl⟩
    · rw [gK_H s h hw]
      have hm : h.f w ∈ h.f '' Hrect := ⟨w, hw, rfl⟩
      rw [h.image] at hm; exact hm.1
    · rw [gK_O s h hw]
      have hm : oChart s w ∈ oChart s '' Oreg := ⟨w, hw, rfl⟩
      rw [image_oChart] at hm
      obtain ⟨z, hz, he⟩ := hm
      rw [← he]; exact basePage_kept s hz
  · intro hp
    rcases page_cases s p with ⟨a, rfl⟩ | ⟨q, hq⟩
    · have hm : annulusPage s a ∈ h.f '' Hrect := by rw [h.image]; exact ⟨hp, a, rfl⟩
      obtain ⟨w, hw, he⟩ := hm
      exact ⟨w, Or.inl hw, by rw [gK_H s h hw, he]⟩
    · have hm := mem_basePage_image s hp hq
      rw [← image_oChart] at hm
      obtain ⟨w, hw, he⟩ := hm
      exact ⟨w, Or.inr hw, by rw [gK_O s h hw, he]⟩

/-! ### Boundary values -/

theorem gK_right (h : HRegion s) {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1) :
    gK s h ⟨1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), leftEdge s) := by
  rcases le_total Y (1 / 2) with hY | hY
  · rw [gK_H s h ⟨by norm_num, le_rfl, h0, hY⟩, h.right h0 hY]
  · have hm : (⟨1 / 4, Y⟩ : ℂ) ∈ Oreg := by
      refine ⟨⟨by norm_num, le_rfl, hY, h1⟩, ?_⟩
      rw [mem_ball, dist_eq_norm, not_lt]
      unfold OutsideCells.Target.c0
      have := Complex.abs_re_le_norm ((⟨1 / 4, Y⟩ : ℂ) - ⟨0, 3 / 4⟩)
      simp only [Complex.sub_re] at this
      norm_num at this ⊢
      linarith
    rw [gK_O s h hm, oChart_right s hY h1]

theorem gK_left (h : HRegion s) {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1) :
    gK s h ⟨-1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), rightEdge s) := by
  rcases le_total Y (1 / 2) with hY | hY
  · rw [gK_H s h ⟨le_rfl, by norm_num, h0, hY⟩, h.left h0 hY]
  · have hm : (⟨-1 / 4, Y⟩ : ℂ) ∈ Oreg := by
      refine ⟨⟨le_rfl, by norm_num, hY, h1⟩, ?_⟩
      rw [mem_ball, dist_eq_norm, not_lt]
      unfold OutsideCells.Target.c0
      have := Complex.abs_re_le_norm ((⟨-1 / 4, Y⟩ : ℂ) - ⟨0, 3 / 4⟩)
      simp only [Complex.sub_re] at this
      norm_num at this ⊢
      linarith
    rw [gK_O s h hm, oChart_left s hY h1]

theorem corner_mem_Oreg {q : ℂ} (hq : ‖q‖ = 8) : OutsideCells.Target.c0 + (5 * q)⁻¹ ∈ Oreg := by
  have hn : ‖(5 * q)⁻¹‖ = 1 / 40 := by rw [norm_inv, norm_mul, hq]; norm_num
  have hre := Complex.abs_re_le_norm (5 * q)⁻¹
  have him := Complex.abs_im_le_norm (5 * q)⁻¹
  rw [hn] at hre him
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Complex.add_re, OutsideCells.Target.c0]; linarith
  · simp only [Complex.add_re, OutsideCells.Target.c0]; linarith
  · simp only [Complex.add_im, OutsideCells.Target.c0]; linarith
  · simp only [Complex.add_im, OutsideCells.Target.c0]; linarith
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact lt_irrefl _

theorem gK_corner (h : HRegion s) {q : ℂ} (hq : ‖q‖ = 8) :
    ((gK s h (OutsideCells.Target.c0 + (5 * q)⁻¹) : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
      outerPage s hq := by
  rw [gK_O s h (corner_mem_Oreg hq), oChart_corner s hq]

theorem gK_seam (h : HRegion s) {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) : gK s h ⟨X, 0⟩ = gK s h ⟨X, 1⟩ := by
  rw [gK_H s h ⟨h1, h2, le_rfl, by norm_num⟩, gK_O s h (mem_Oreg_of_one h1 h2), h.top h1 h2, oChart_top s h1 h2]

/-! ### Descent to the torus -/

/-- **A map continuous on a compact lift region and constant on the fibres of `π` descends continuously.** -/
theorem exists_descend {Z : Type*} [TopologicalSpace Z] {K : Set ℂ} (hK : IsCompact K) (g : ℂ → Z)
    (hg : ContinuousOn g K) (hfib : ∀ w ∈ K, ∀ w' ∈ K, π w = π w' → g w = g w') :
    ∃ G : π '' K → Z, Continuous G ∧ ∀ w (hw : w ∈ K), G ⟨π w, w, hw, rfl⟩ = g w := by
  let q : K → π '' K := fun w => ⟨π w, w, w.2, rfl⟩
  have hqc : Continuous q := (TorusCore.continuous_π.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hq : Topology.IsQuotientMap q := (hqc.isClosedMap).isQuotientMap hqc hqs
  let G : π '' K → Z := fun y => g ((Function.surjInv hqs y : K) : ℂ)
  have hG : ∀ w : K, G (q w) = g w := by
    intro w
    have h1 : q (Function.surjInv hqs (q w)) = q w := Function.surjInv_eq hqs _
    exact hfib _ (Function.surjInv hqs (q w)).2 _ w.2 (congrArg Subtype.val h1)
  refine ⟨G, ?_, fun w hw => hG ⟨w, hw⟩⟩
  rw [hq.continuous_iff]
  have : G ∘ q = fun w : K => g w := funext hG
  rw [this]
  exact (continuousOn_iff_continuous_domRestrict.mp hg)

theorem Kpage_fib {w w' : ℂ} (hw : w ∈ Kpage) (hw' : w' ∈ Kpage) (he : π w = π w') :
    w = w' ∨ (w.im = 0 ∧ w' = w + Complex.I) ∨ (w'.im = 0 ∧ w = w' + Complex.I) := by
  obtain ⟨m, n, hmn⟩ := TorusCore.π_eq_π_iff.mp he
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  simp at hre him
  have hb : ∀ {z : ℂ}, z ∈ Kpage → -1 / 4 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
    rintro z (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3, h4⟩, -⟩)
    · exact ⟨h1, h2, h3, by linarith⟩
    · exact ⟨h1, h2, by linarith, h4⟩
  obtain ⟨a1, a2, a3, a4⟩ := hb hw
  obtain ⟨b1, b2, b3, b4⟩ := hb hw'
  have hm : m = 0 := by
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < m := by linarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have hn1' : n ≤ 1 := by exact_mod_cast hn1
  have hn2' : -1 ≤ n := by exact_mod_cast hn2
  subst hm
  rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl
  · right; left
    push_cast at hre him
    refine ⟨by linarith, Complex.ext (by simp; linarith) (by simp; linarith)⟩
  · left
    push_cast at hre him
    exact Complex.ext (by linarith) (by linarith)
  · right; right
    push_cast at hre him
    refine ⟨by linarith, Complex.ext (by simp; linarith) (by simp; linarith)⟩

theorem gK_fib (h : HRegion s) : ∀ w ∈ Kpage, ∀ w' ∈ Kpage, π w = π w' → gK s h w = gK s h w' := by
  intro w hw w' hw' he
  rcases Kpage_fib hw hw' he with rfl | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
  · rfl
  · have hb : -1 / 4 ≤ w.re ∧ w.re ≤ 1 / 4 := by
      rcases hw with ⟨h1, h2, -, -⟩ | ⟨⟨h1, h2, -, -⟩, -⟩ <;> exact ⟨h1, h2⟩
    have hw0 : w = ⟨w.re, 0⟩ := Complex.ext rfl h0
    have hw1 : w + Complex.I = ⟨w.re, 1⟩ := Complex.ext (by simp) (by simp [h0])
    rw [hw1, hw0, gK_seam s h hb.1 hb.2]
  · have hb : -1 / 4 ≤ w'.re ∧ w'.re ≤ 1 / 4 := by
      rcases hw' with ⟨h1, h2, -, -⟩ | ⟨⟨h1, h2, -, -⟩, -⟩ <;> exact ⟨h1, h2⟩
    have hw0 : w' = ⟨w'.re, 0⟩ := Complex.ext rfl h0
    have hw1 : w' + Complex.I = ⟨w'.re, 1⟩ := Complex.ext (by simp) (by simp [h0])
    rw [hw1, hw0, gK_seam s h hb.1 hb.2]

/-- **The kept part of the chart on the torus.** -/
def Gtor (h : HRegion s) : π '' Kpage → Page s :=
  (exists_descend isCompact_Kpage (gK s h) (continuousOn_gK s h) (gK_fib s h)).choose

theorem continuous_Gtor (h : HRegion s) : Continuous (Gtor s h) :=
  (exists_descend isCompact_Kpage (gK s h) (continuousOn_gK s h) (gK_fib s h)).choose_spec.1

theorem Gtor_π (h : HRegion s) {w : ℂ} (hw : w ∈ Kpage) : Gtor s h ⟨π w, w, hw, rfl⟩ = gK s h w :=
  (exists_descend isCompact_Kpage (gK s h) (continuousOn_gK s h) (gK_fib s h)).choose_spec.2 w hw

theorem Gtor_injective (h : HRegion s) : Function.Injective (Gtor s h) := by
  rintro ⟨_, w, hw, rfl⟩ ⟨_, w', hw', rfl⟩ he
  rw [Gtor_π s h hw, Gtor_π s h hw'] at he
  apply Subtype.ext
  show π w = π w'
  have hI : ∀ z : ℂ, π (z + Complex.I) = π z := by
    intro z
    have := TorusCore.π_add_lat z 0 1
    rw [show z + (((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I) = z + Complex.I by push_cast; ring] at this
    exact this
  rcases gK_inj s h hw hw' he with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact (hI w).symm
  · exact hI w'

theorem range_Gtor (h : HRegion s) : range (Gtor s h) = keptPage s := by
  rw [← image_gK s h]
  ext p; constructor
  · rintro ⟨⟨_, w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (Gtor_π s h hw).symm⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨π w, w, hw, rfl⟩, Gtor_π s h hw⟩

end Poincare4D.ActualBoundaryPsi
