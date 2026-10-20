import ActualBoundaryPsiTargetCells
import ActualBoundaryPsiTorusChartPage

/-!
# E2.7i: the two outside cell maps

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'`. Receipt 71 gives the torus side of the outside region as two
closed Jordan cells, bounded by `Target.Lu` and `Target.Ld`. Receipt 69 gives the page side, bounded by `Lup` and `Ldn`.
This file builds the two plane homeomorphisms carrying one onto the other.

* **`exists_cell_map`** (generic): two loops with the same parameter give a plane homeomorphism. It carries the closed
  cell of one onto the closed cell of the other, pointwise `g t ↦ f t` on the boundary
  (`exists_homeomorph_images_of_loops`, then `Schoenflies.jordan_schoenflies_of_homeomorph`).
* The four boundary loops are built from the library glued parametrisation `Schoenflies.concatenate`, with the
  pairing of the handoff `e5b9299ad`:
  * `Iu ↔ semiU` and `Id ↔ semiD`;
  * `K1 ↔ kapR` and `K2 ↔ kapL`;
  * `TR ↔ aUR` and `TL ↔ aDR` (port `+1`);
  * `BR ↔ aUL` and `BL ↔ aDL` (port `-1`);
  * `RS ↔ edge false` and `LS ↔ edge true`.
* **`cell_up`, `cell_dn`**: the two homeomorphisms, with these exact boundary values. The pairing on the cuts `K1`, `K2`
  is the same in both cells.

Not claimed: the page points, the pasted chart, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge

local notation "rp" => GeneratorOutsideCutQuad.repr

/-! ### Curves on `[0, 1]` -/

/-- A curve of `ℂ` on the unit interval, read as a map `ℝ → E2`. -/
def lift (c : C(unitInterval, ℂ)) : ℝ → E2 := fun t => rp (c (Set.projIcc 0 1 zero_le_one t))

theorem lift_apply (c : C(unitInterval, ℂ)) {t : ℝ} (ht : t ∈ unitInterval) : lift c t = rp (c ⟨t, ht⟩) := by
  unfold lift; rw [Set.projIcc_of_mem _ ht]

theorem continuous_lift (c : C(unitInterval, ℂ)) : Continuous (lift c) :=
  GeneratorOutsideCutQuad.repr.continuous.comp (c.continuous.comp continuous_projIcc)

theorem injOn_lift {c : C(unitInterval, ℂ)} (hc : Function.Injective c) : InjOn (lift c) unitInterval := by
  intro s hs t ht h
  rw [lift_apply c hs, lift_apply c ht] at h
  exact congrArg Subtype.val (hc (repr_inj h))

theorem image_lift (c : C(unitInterval, ℂ)) : lift c '' unitInterval = range (toE c) := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (lift_apply c ht).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, lift_apply c t.2⟩

theorem lift_zero (c : C(unitInterval, ℂ)) : lift c 0 = rp (c 0) := lift_apply c zero_mem
theorem lift_one (c : C(unitInterval, ℂ)) : lift c 1 = rp (c 1) := lift_apply c one_mem

/-- The reversed curve. -/
def rev (f : ℝ → E2) : ℝ → E2 := fun t => f (1 - t)

theorem rev_mem {t : ℝ} (ht : t ∈ unitInterval) : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem image_rev (f : ℝ → E2) : rev f '' unitInterval = f '' unitInterval := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, rev_mem ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, rev_mem ht, by simp [rev]⟩

theorem rev_zero (f : ℝ → E2) : rev f 0 = f 1 := by simp [rev]
theorem rev_one (f : ℝ → E2) : rev f 1 = f 0 := by simp [rev]

/-- A continuous injective curve on `[0, 1]`. -/
structure PA (f : ℝ → E2) : Prop where
  cont : ContinuousOn f unitInterval
  inj : InjOn f unitInterval

theorem PA.of_lift {c : C(unitInterval, ℂ)} (hc : Function.Injective c) : PA (lift c) :=
  ⟨(continuous_lift c).continuousOn, injOn_lift hc⟩

theorem PA.rev {f : ℝ → E2} (h : PA f) : PA (rev f) :=
  ⟨h.cont.comp (by fun_prop) (fun t ht => rev_mem ht), fun s hs t ht hst => by
    have := h.inj (rev_mem hs) (rev_mem ht) hst; linarith⟩

theorem PA.cat {f g : ℝ → E2} (hf : PA f) (hg : PA g) (hmid : f 1 = g 0)
    (hmeet : ∀ z ∈ f '' unitInterval, z ∈ g '' unitInterval → z = f 1) : PA (Schoenflies.concatenate f g) :=
  ⟨Schoenflies.continuousOn_concatenate hf.cont hg.cont hmid, Schoenflies.injOn_concatenate hf.inj hg.inj hmid hmeet⟩

/-! ### Pairings descend to the pieces -/

theorem pair_cat {F : E2 → E2} {f₁ f₂ g₁ g₂ : ℝ → E2} (hg : g₁ 1 = g₂ 0) (hf : f₁ 1 = f₂ 0)
    (h : ∀ t ∈ unitInterval, F (Schoenflies.concatenate g₁ g₂ t) = Schoenflies.concatenate f₁ f₂ t) :
    (∀ t ∈ unitInterval, F (g₁ t) = f₁ t) ∧ (∀ t ∈ unitInterval, F (g₂ t) = f₂ t) := by
  constructor
  · intro t ht
    have h1 : t / 2 ≤ 1 / 2 := by linarith [ht.2]
    have := h (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [Schoenflies.concatenate_of_le h1, Schoenflies.concatenate_of_le h1, show 2 * (t / 2) = t by ring] at this
  · intro t ht
    have hu : (t + 1) / 2 ∈ Schoenflies.upperHalf := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := h ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [Schoenflies.concatenate_upperHalf hg hu, Schoenflies.concatenate_upperHalf hf hu,
      show 2 * ((t + 1) / 2) - 1 = t by ring] at this

theorem pair_rev {F : E2 → E2} {f g : ℝ → E2} (h : ∀ t ∈ unitInterval, F (rev g t) = rev f t) :
    ∀ t ∈ unitInterval, F (g t) = f t := by
  intro t ht
  have := h (1 - t) (rev_mem ht)
  simpa [rev] using this

/-! ### The generic cell map -/

/-- **Two loops with the same parameter give a plane homeomorphism carrying one closed Jordan cell onto the other**,
pointwise `g t ↦ f t` on the boundary. -/
theorem exists_cell_map {f g : ℝ → E2} (hf : Schoenflies.IsLoop f) (hg : Schoenflies.IsLoop g) :
    ∃ F : E2 ≃ₜ E2, (∀ t ∈ unitInterval, F (g t) = f t) ∧
      F '' closure (Schoenflies.inside (g '' unitInterval)) = closure (Schoenflies.inside (f '' unitInterval)) := by
  obtain ⟨e, he⟩ := TorusCore.exists_homeomorph_images_of_loops hg hf
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
  have hval : ∀ t ∈ unitInterval, F (g t) = f t := by
    intro t ht
    have := hF ⟨g t, t, ht, rfl⟩
    rw [this, he t ht]
  refine ⟨F, hval, ?_⟩
  have himg : F '' (g '' unitInterval) = f '' unitInterval := by
    ext z; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (hval t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨g t, ⟨t, ht, rfl⟩, hval t ht⟩
  rw [F.image_closure, PlanarJordan.image_inside, himg]

/-! ### Extra torus-side meets -/

namespace Target

theorem n_Iu_BR : ∀ w ∈ hIu, w ∉ hBR := by
  rintro w ⟨h1, -⟩ ⟨h4, -, -⟩; have := (circ_im_le h1).1; linarith
theorem m_K2a_BR : ∀ w ∈ hK2a, w ∈ hBR → w = pB := by
  rintro w ⟨-, -, h3⟩ ⟨h4, -, -⟩
  exact Complex.ext (by show w.re = 1 / 8; rw [h4] at h3; linarith) h4
theorem n_K2b_BR : ∀ w ∈ hK2b, w ∉ hBR := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_RS_K1 : ∀ w ∈ hRS, w ∉ hK1 := by
  rintro w ⟨h1, -, -⟩ ⟨-, h5, h6⟩; linarith
theorem m_TR_K1 : ∀ w ∈ hTR, w ∈ hK1 → w = pT := by
  rintro w ⟨h1, -, -⟩ ⟨-, -, h6⟩
  exact Complex.ext (by show w.re = 1 / 8; rw [h1] at h6; linarith) h1
theorem n_Iu_RS : ∀ w ∈ hIu, w ∉ hRS := by
  rintro w ⟨h1, -⟩ ⟨h4, -, -⟩; have := (circ_re_le h1).2; linarith
theorem n_Iu_TR : ∀ w ∈ hIu, w ∉ hTR := by
  rintro w ⟨-, h2⟩ ⟨h4, -, -⟩; linarith
theorem n_K2a_RS : ∀ w ∈ hK2a, w ∉ hRS := by
  rintro w ⟨h1, -, h3⟩ ⟨h4, -, -⟩; linarith
theorem n_K2b_RS : ∀ w ∈ hK2b, w ∉ hRS := by
  rintro w ⟨h1, h2, h3⟩ ⟨h4, -, -⟩; linarith
theorem n_K2a_TR : ∀ w ∈ hK2a, w ∉ hTR := by
  rintro w ⟨-, h2, -⟩ ⟨h4, -, -⟩; linarith
theorem n_K2b_TR : ∀ w ∈ hK2b, w ∉ hTR := by
  rintro w ⟨-, h2, -⟩ ⟨h4, -, -⟩; linarith
theorem n_BR_K1 : ∀ w ∈ hBR, w ∉ hK1 := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith

theorem img (g : C(unitInterval, ℂ)) {S : Set ℂ} (h : range g = S) : lift g '' unitInterval = rp '' S := by
  rw [image_lift, range_toE', h]

/-- The bent cut as one curve, from `B` through `V` to `L`. -/
def tK2 : ℝ → E2 := Schoenflies.concatenate (lift gK2a) (lift gK2b)

theorem tK2_mid : lift gK2a 1 = lift gK2b 0 := by rw [lift_one, lift_zero, gK2a, gK2b, cseg_one, cseg_zero]

theorem image_tK2 : tK2 '' unitInterval = eK2 := by
  rw [tK2, Schoenflies.image_concatenate tK2_mid, img gK2a range_gK2a, img gK2b range_gK2b]; rfl

theorem tK2_zero : tK2 0 = rp pB := by rw [tK2, Schoenflies.concatenate_zero, lift_zero, gK2a, cseg_zero]
theorem tK2_one : tK2 1 = rp pL := by rw [tK2, Schoenflies.concatenate_one, lift_one, gK2b, cseg_one]

theorem pa_tK2 : PA tK2 := by
  refine PA.cat (PA.of_lift (cseg_injective pB_ne_pV)) (PA.of_lift (cseg_injective pV_ne_pL)) tK2_mid ?_
  rw [img gK2a range_gK2a, img gK2b range_gK2b, lift_one, gK2a, cseg_one]
  exact img_meet m_K2a_K2b

theorem pa_gIu : PA (lift gIu) :=
  PA.of_lift (circSeg_injective (by norm_num) (by linarith [Real.pi_pos])
    (by rw [show -Real.pi - 0 = -Real.pi by ring, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))
theorem pa_gId : PA (lift gId) :=
  PA.of_lift (circSeg_injective (by norm_num) (by linarith [Real.pi_pos])
    (by rw [show Real.pi - 0 = Real.pi by ring, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))

/-! ### The lower-right cell boundary loop -/

def gUpA : ℝ → E2 := Schoenflies.concatenate (Schoenflies.concatenate (lift gIu) (rev tK2)) (rev (lift gBR))
def gUpB : ℝ → E2 := Schoenflies.concatenate (Schoenflies.concatenate (rev (lift gRS)) (rev (lift gTR))) (rev (lift gK1))
def gUp : ℝ → E2 := Schoenflies.concatenate gUpA gUpB

theorem gUp_j1 : lift gIu 1 = rev tK2 0 := by rw [lift_one, gIu_one, rev_zero, tK2_one]
theorem gUp_j2 : Schoenflies.concatenate (lift gIu) (rev tK2) 1 = rev (lift gBR) 0 := by
  rw [Schoenflies.concatenate_one, rev_one, tK2_zero, rev_zero, lift_one, gBR, cseg_one]
theorem gUp_j3 : rev (lift gRS) 1 = rev (lift gTR) 0 := by
  rw [rev_one, rev_zero, lift_zero, lift_one, gRS, gTR, cseg_zero, cseg_one]
theorem gUp_j4 : Schoenflies.concatenate (rev (lift gRS)) (rev (lift gTR)) 1 = rev (lift gK1) 0 := by
  rw [Schoenflies.concatenate_one, rev_one, rev_zero, lift_zero, lift_one, gTR, gK1, cseg_zero, cseg_one]
theorem gUpA_zero : gUpA 0 = rp pR := by
  rw [gUpA, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero, gIu_zero]
theorem gUpA_one : gUpA 1 = rp cBR := by
  rw [gUpA, Schoenflies.concatenate_one, rev_one, lift_zero, gBR, cseg_zero]
theorem gUpB_zero : gUpB 0 = rp cBR := by
  rw [gUpB, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, rev_zero, lift_one, gRS, cseg_one]
theorem gUpB_one : gUpB 1 = rp pR := by
  rw [gUpB, Schoenflies.concatenate_one, rev_one, lift_zero, gK1, cseg_zero]

theorem image_gUpA : gUpA '' unitInterval = eIu ∪ eK2 ∪ eBR := by
  rw [gUpA, Schoenflies.image_concatenate gUp_j2, Schoenflies.image_concatenate gUp_j1, image_rev, image_rev,
    image_tK2, img gIu range_gIu, img gBR range_gBR]; rfl

theorem image_gUpB : gUpB '' unitInterval = eRS ∪ eTR ∪ eK1 := by
  rw [gUpB, Schoenflies.image_concatenate gUp_j4, Schoenflies.image_concatenate gUp_j3, image_rev, image_rev,
    image_rev, img gRS range_gRS, img gTR range_gTR, img gK1 range_gK1]; rfl

theorem pa_gUpA : PA gUpA := by
  have h1 : PA (Schoenflies.concatenate (lift gIu) (rev tK2)) := by
    refine PA.cat pa_gIu pa_tK2.rev gUp_j1 ?_
    rw [image_rev, image_tK2, img gIu range_gIu, lift_one, gIu_one]
    rintro z hz (hz' | hz')
    · exact (img_disj n_Iu_K2a z hz hz').elim
    · exact img_meet m_Iu_K2b z hz hz'
  refine PA.cat h1 (PA.of_lift (cseg_injective cBR_ne_pB)).rev gUp_j2 ?_
  rw [Schoenflies.image_concatenate gUp_j1, image_rev, image_rev, image_tK2, img gIu range_gIu, img gBR range_gBR,
    gUp_j2, rev_zero, lift_one, gBR, cseg_one]
  rintro z (hz | (hz | hz)) hz'
  · exact (img_disj n_Iu_BR z hz hz').elim
  · exact img_meet m_K2a_BR z hz hz'
  · exact (img_disj n_K2b_BR z hz hz').elim

theorem pa_gUpB : PA gUpB := by
  have h1 : PA (Schoenflies.concatenate (rev (lift gRS)) (rev (lift gTR))) := by
    refine PA.cat (PA.of_lift (cseg_injective cTR_ne_cBR)).rev (PA.of_lift (cseg_injective pT_ne_cTR)).rev gUp_j3 ?_
    rw [image_rev, image_rev, img gRS range_gRS, img gTR range_gTR, rev_one, lift_zero, gRS, cseg_zero]
    intro z hz hz'
    exact img_meet m_TR_RS z hz' hz
  refine PA.cat h1 (PA.of_lift (cseg_injective pR_ne_pT)).rev gUp_j4 ?_
  rw [Schoenflies.image_concatenate gUp_j3, image_rev, image_rev, image_rev, img gRS range_gRS, img gTR range_gTR,
    img gK1 range_gK1, gUp_j4, rev_zero, lift_one, gK1, cseg_one]
  rintro z (hz | hz) hz'
  · exact (img_disj n_RS_K1 z hz hz').elim
  · exact img_meet m_TR_K1 z hz hz'

theorem loop_gUp : Schoenflies.IsLoop gUp := by
  refine Schoenflies.IsLoop.concatenate pa_gUpA.cont pa_gUpA.inj pa_gUpB.cont pa_gUpB.inj
    (by rw [gUpA_one, gUpB_zero]) (by rw [gUpB_one, gUpA_zero]) ?_
  rw [image_gUpA, image_gUpB, gUpA_zero, gUpA_one]
  rintro z ((hz | (hz | hz)) | hz) ((hz' | hz') | hz')
  · exact (img_disj n_Iu_RS z hz hz').elim
  · exact (img_disj n_Iu_TR z hz hz').elim
  · exact Or.inl (img_meet m_K1_Iu z hz' hz)
  · exact (img_disj n_K2a_RS z hz hz').elim
  · exact (img_disj n_K2a_TR z hz hz').elim
  · exact (img_disj n_K1_K2a z hz' hz).elim
  · exact (img_disj n_K2b_RS z hz hz').elim
  · exact (img_disj n_K2b_TR z hz hz').elim
  · exact (img_disj n_K1_K2b z hz' hz).elim
  · exact Or.inr (img_meet m_RS_BR z hz' hz)
  · exact (img_disj n_TR_BR z hz' hz).elim
  · exact (img_disj n_BR_K1 z hz hz').elim

theorem image_gUp : gUp '' unitInterval = Lu := by
  rw [gUp, Schoenflies.image_concatenate (by rw [gUpA_one, gUpB_zero]), image_gUpA, image_gUpB]
  ext z; simp only [Lu, Ou, P, eK2, mem_union]; tauto

/-! ### The upper-left cell boundary loop -/

def gDnA : ℝ → E2 := Schoenflies.concatenate (Schoenflies.concatenate (lift gK1) (lift gTL)) (lift gLS)
def gDnB : ℝ → E2 := Schoenflies.concatenate (Schoenflies.concatenate (lift gBL) tK2) (rev (lift gId))
def gDn : ℝ → E2 := Schoenflies.concatenate gDnA gDnB

theorem gDn_j1 : lift gK1 1 = lift gTL 0 := by rw [lift_one, lift_zero, gK1, gTL, cseg_one, cseg_zero]
theorem gDn_j2 : Schoenflies.concatenate (lift gK1) (lift gTL) 1 = lift gLS 0 := by
  rw [Schoenflies.concatenate_one, lift_one, lift_zero, gTL, gLS, cseg_one, cseg_zero]
theorem gDn_j3 : lift gBL 1 = tK2 0 := by rw [lift_one, gBL, cseg_one, tK2_zero]
theorem gDn_j4 : Schoenflies.concatenate (lift gBL) tK2 1 = rev (lift gId) 0 := by
  rw [Schoenflies.concatenate_one, tK2_one, rev_zero, lift_one, gId_one]
theorem gDnA_zero : gDnA 0 = rp pR := by
  rw [gDnA, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero, gK1, cseg_zero]
theorem gDnA_one : gDnA 1 = rp cBL := by
  rw [gDnA, Schoenflies.concatenate_one, lift_one, gLS, cseg_one]
theorem gDnB_zero : gDnB 0 = rp cBL := by
  rw [gDnB, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero, gBL, cseg_zero]
theorem gDnB_one : gDnB 1 = rp pR := by
  rw [gDnB, Schoenflies.concatenate_one, rev_one, lift_zero, gId_zero]

theorem image_gDnA : gDnA '' unitInterval = eK1 ∪ eTL ∪ eLS := by
  rw [gDnA, Schoenflies.image_concatenate gDn_j2, Schoenflies.image_concatenate gDn_j1, img gK1 range_gK1,
    img gTL range_gTL, img gLS range_gLS]; rfl

theorem image_gDnB : gDnB '' unitInterval = eBL ∪ eK2 ∪ eId := by
  rw [gDnB, Schoenflies.image_concatenate gDn_j4, Schoenflies.image_concatenate gDn_j3, image_rev, image_tK2,
    img gBL range_gBL, img gId range_gId]; rfl

theorem pa_gDnA : PA gDnA := by
  have h1 : PA (Schoenflies.concatenate (lift gK1) (lift gTL)) := by
    refine PA.cat (PA.of_lift (cseg_injective pR_ne_pT)) (PA.of_lift (cseg_injective pT_ne_cTL)) gDn_j1 ?_
    rw [img gK1 range_gK1, img gTL range_gTL, lift_one, gK1, cseg_one]
    exact img_meet m_K1_TL
  refine PA.cat h1 (PA.of_lift (cseg_injective cTL_ne_cBL)) gDn_j2 ?_
  rw [Schoenflies.image_concatenate gDn_j1, img gK1 range_gK1, img gTL range_gTL, img gLS range_gLS, gDn_j2,
    lift_zero, gLS, cseg_zero]
  rintro z (hz | hz) hz'
  · exact (img_disj n_K1_LS z hz hz').elim
  · exact img_meet m_TL_LS z hz hz'

theorem pa_gDnB : PA gDnB := by
  have h1 : PA (Schoenflies.concatenate (lift gBL) tK2) := by
    refine PA.cat (PA.of_lift (cseg_injective cBL_ne_pB)) pa_tK2 gDn_j3 ?_
    rw [img gBL range_gBL, image_tK2, lift_one, gBL, cseg_one]
    rintro z hz (hz' | hz')
    · exact img_meet m_BL_K2a z hz hz'
    · exact (img_disj n_BL_K2b z hz hz').elim
  refine PA.cat h1 pa_gId.rev gDn_j4 ?_
  rw [Schoenflies.image_concatenate gDn_j3, image_rev, img gBL range_gBL, image_tK2, img gId range_gId, gDn_j4,
    rev_zero, lift_one, gId_one]
  rintro z (hz | (hz | hz)) hz'
  · obtain ⟨w, hw, rfl⟩ := hz'
    obtain ⟨w', hw', he⟩ := hz
    rw [rp_inj he] at hw'
    exact (n_BL_circ hw' hw.1).elim
  · exact (img_disj n_K2a_Id z hz hz').elim
  · exact img_meet m_K2b_Id z hz hz'

theorem loop_gDn : Schoenflies.IsLoop gDn := by
  refine Schoenflies.IsLoop.concatenate pa_gDnA.cont pa_gDnA.inj pa_gDnB.cont pa_gDnB.inj
    (by rw [gDnA_one, gDnB_zero]) (by rw [gDnB_one, gDnA_zero]) ?_
  rw [image_gDnA, image_gDnB, gDnA_zero, gDnA_one]
  have hId : ∀ {z : E2} {S : Set ℂ}, z ∈ rp '' S → z ∈ eId → (∀ w ∈ S, ‖w - c0‖ = 1 / 40 → False) → False := by
    intro z S hz hz' h
    obtain ⟨w, hw, rfl⟩ := hz'
    obtain ⟨w', hw', he⟩ := hz
    rw [rp_inj he] at hw'
    exact h w hw' hw.1
  rintro z ((hz | hz) | hz) ((hz' | (hz' | hz')) | hz')
  · exact (img_disj n_K1_BL z hz hz').elim
  · exact (img_disj n_K1_K2a z hz hz').elim
  · exact (img_disj n_K1_K2b z hz hz').elim
  · exact Or.inl (img_meet m_K1_Id z hz hz')
  · exact (img_disj n_TL_BL z hz hz').elim
  · exact (img_disj n_TL_K2a z hz hz').elim
  · exact (img_disj n_TL_K2b z hz hz').elim
  · exact (hId hz hz' (fun w hw h => n_TL_circ hw h)).elim
  · exact Or.inr (img_meet m_LS_BL z hz hz')
  · exact (img_disj n_LS_K2a z hz hz').elim
  · exact (img_disj n_LS_K2b z hz hz').elim
  · exact (hId hz hz' (fun w hw h => n_LS_circ hw h)).elim

theorem image_gDn : gDn '' unitInterval = Ld := by
  rw [gDn, Schoenflies.image_concatenate (by rw [gDnA_one, gDnB_zero]), image_gDnA, image_gDnB]
  ext z; simp only [Ld, A1, Od, eK2, mem_union]; tauto

end Target


/-! ### The page-side boundary loops (receipt 69) -/

section source
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hrpi in
theorem AUR_sub_Cn {z : E2} (hz : z ∈ eAUR r) : z ∈ Cn hr0 hstrip := Or.inl (Or.inl (Or.inl hz))
omit hrpi in
theorem EF_sub_Cn {z : E2} (hz : z ∈ eEF hr0 hstrip) : z ∈ Cn hr0 hstrip := Or.inl (Or.inl (Or.inr hz))
omit hrpi in
theorem AUL_sub_Cn {z : E2} (hz : z ∈ eAUL r) : z ∈ Cn hr0 hstrip := Or.inl (Or.inr hz)
omit hrpi in
theorem ADR_sub_Cn {z : E2} (hz : z ∈ eADR r) : z ∈ Cn hr0 hstrip := Or.inr (Or.inl (Or.inl hz))
omit hrpi in
theorem ET_sub_Cn {z : E2} (hz : z ∈ eET hr0 hstrip) : z ∈ Cn hr0 hstrip := Or.inr (Or.inl (Or.inr hz))
omit hrpi in
theorem ADL_sub_Cn {z : E2} (hz : z ∈ eADL r) : z ∈ Cn hr0 hstrip := Or.inr (Or.inr hz)

omit hr0 hrpi hstrip in
/-- The boundary loop of `Lup`, first half: `semiU`, then `kapL` and `aUL` backwards. -/
def fUpA (r : ℝ) : ℝ → E2 :=
  Schoenflies.concatenate (Schoenflies.concatenate (lift semiU) (rev (lift kapL))) (rev (lift (aUL r)))
omit hrpi in
/-- The boundary loop of `Lup`, second half: the outer ribbon edge, `aUR` and `kapR`, all backwards. -/
def fUpB : ℝ → E2 :=
  Schoenflies.concatenate (Schoenflies.concatenate (rev (lift (GeneratorOutsideCutQuad.edge hr0 hstrip false))) (rev (lift (aUR r))))
    (rev (lift kapR))
omit hrpi in
def fUp : ℝ → E2 := Schoenflies.concatenate (fUpA r) (fUpB hr0 hstrip)

omit hr0 hrpi hstrip in
theorem fUp_j1 : lift semiU 1 = rev (lift kapL) 0 := by rw [lift_one, rev_zero, lift_one, semiU_one, kapL_one]
omit hr0 hrpi hstrip in
theorem fUp_j2 : Schoenflies.concatenate (lift semiU) (rev (lift kapL)) 1 = rev (lift (aUL r)) 0 := by
  rw [Schoenflies.concatenate_one, rev_one, rev_zero, lift_zero, lift_one, kapL_zero, aUL_one]
theorem fUp_j3 : rev (lift (GeneratorOutsideCutQuad.edge hr0 hstrip false)) 1 = rev (lift (aUR r)) 0 := by
  rw [rev_one, rev_zero, lift_zero, lift_one, edge_false_zero hr0 hrpi hstrip]
omit hrpi in
theorem fUp_j4 :
    Schoenflies.concatenate (rev (lift (GeneratorOutsideCutQuad.edge hr0 hstrip false))) (rev (lift (aUR r))) 1 = rev (lift kapR) 0 := by
  rw [Schoenflies.concatenate_one, rev_one, rev_zero, lift_zero, lift_one, aUR_zero, kapR_one]
omit hr0 hrpi hstrip in
theorem fUpA_zero : fUpA r 0 = p3 := by
  rw [fUpA, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero, semiU_zero]; rfl
omit hr0 hrpi hstrip in
theorem fUpA_one : fUpA r 1 = rp (aUL r 0) := by rw [fUpA, Schoenflies.concatenate_one, rev_one, lift_zero]
theorem fUpB_zero : fUpB hr0 hstrip 0 = rp (aUL r 0) := by
  rw [fUpB, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, rev_zero, lift_one,
    edge_false_one hr0 hrpi hstrip]
omit hrpi in
theorem fUpB_one : fUpB hr0 hstrip 1 = p3 := by
  rw [fUpB, Schoenflies.concatenate_one, rev_one, lift_zero, kapR_zero]; rfl

omit hr0 hrpi hstrip in
theorem image_fUpA : fUpA r '' unitInterval = eSU ∪ eKL ∪ eAUL r := by
  rw [fUpA, Schoenflies.image_concatenate fUp_j2, Schoenflies.image_concatenate fUp_j1, image_rev, image_rev,
    image_lift, image_lift, image_lift]; rfl

theorem image_fUpB : fUpB hr0 hstrip '' unitInterval = eEF hr0 hstrip ∪ eAUR r ∪ eKR := by
  rw [fUpB, Schoenflies.image_concatenate (fUp_j4 hr0 hstrip), Schoenflies.image_concatenate (fUp_j3 hr0 hrpi hstrip),
    image_rev, image_rev, image_rev, image_lift, image_lift, image_lift]; rfl

theorem pa_fUpA : PA (fUpA r) := by
  have h1 : PA (Schoenflies.concatenate (lift semiU) (rev (lift kapL))) := by
    refine PA.cat (PA.of_lift semiU_injective) (PA.of_lift kapL_injective).rev fUp_j1 ?_
    rw [image_rev, image_lift, image_lift, lift_one, semiU_one]
    intro z hz hz'
    exact m_SU_KL hz hz'
  have h2 : PA (rev (lift (aUL r))) := (PA.of_lift (aUL_injective hr0 hrpi)).rev
  have hj : Schoenflies.concatenate (lift semiU) (rev (lift kapL)) 1 = rev (lift (aUL r)) 0 := fUp_j2
  refine PA.cat h1 h2 hj ?_
  rw [Schoenflies.image_concatenate fUp_j1, image_rev, image_rev, image_lift, image_lift, image_lift, hj, rev_zero,
    lift_one, aUL_one]
  rintro z (hz | hz) hz'
  · exact (semiU_not_Cn hr0 hstrip hz (AUL_sub_Cn hr0 hstrip hz')).elim
  · exact m_KL_portL dist_aUL hz hz'

theorem pa_fUpB : PA (fUpB hr0 hstrip) := by
  have h1 : PA (Schoenflies.concatenate (rev (lift (GeneratorOutsideCutQuad.edge hr0 hstrip false))) (rev (lift (aUR r)))) := by
    refine PA.cat (PA.of_lift (GeneratorOutsideCutQuad.injective_edge hr0 hstrip false)).rev
      (PA.of_lift (aUR_injective hr0 hrpi)).rev (fUp_j3 hr0 hrpi hstrip) ?_
    rw [image_rev, image_rev, image_lift, image_lift, rev_one, lift_zero, edge_false_zero hr0 hrpi hstrip]
    intro z hz hz'
    exact m_AUR_EF hr0 hrpi hstrip hz' hz
  refine PA.cat h1 (PA.of_lift kapR_injective).rev (fUp_j4 hr0 hstrip) ?_
  rw [Schoenflies.image_concatenate (fUp_j3 hr0 hrpi hstrip), image_rev, image_rev, image_rev, image_lift, image_lift,
    image_lift, fUp_j4 hr0 hstrip, rev_zero, lift_one, kapR_one]
  rintro z (hz | hz) hz'
  · exact (kapR_ne_edge' hr0 hstrip false hz' hz).elim
  · exact m_KR_portR dist_aUR hz' hz

theorem loop_fUp : Schoenflies.IsLoop (fUp hr0 hstrip) := by
  have hA := pa_fUpA hr0 hrpi hstrip
  have hB := pa_fUpB hr0 hrpi hstrip
  refine Schoenflies.IsLoop.concatenate hA.cont hA.inj hB.cont hB.inj
    (by rw [fUpA_one, fUpB_zero hr0 hrpi hstrip]) (by rw [fUpB_one, fUpA_zero]) ?_
  rw [image_fUpA, image_fUpB hr0 hrpi hstrip, fUpA_zero, fUpA_one]
  rintro z ((hz | hz) | hz) ((hz' | hz') | hz')
  · exact (semiU_not_Cn hr0 hstrip hz (EF_sub_Cn hr0 hstrip hz')).elim
  · exact (semiU_not_Cn hr0 hstrip hz (AUR_sub_Cn hr0 hstrip hz')).elim
  · exact Or.inl (m_SU_KR hz hz')
  · exact (kapL_ne_edge' hr0 hstrip false hz hz').elim
  · exact (n_KL_portR dist_aUR hz hz').elim
  · exact (kapR_ne_kapL' hz' hz).elim
  · exact Or.inr (m_EF_AUL hr0 hrpi hstrip hz' hz)
  · exact (n_ports dist_aUR dist_aUL hz' hz).elim
  · exact (n_KR_portL dist_aUL hz' hz).elim

theorem image_fUp : fUp hr0 hstrip '' unitInterval = Lup hr0 hstrip := by
  rw [fUp, Schoenflies.image_concatenate (by rw [fUpA_one, fUpB_zero hr0 hrpi hstrip]), image_fUpA,
    image_fUpB hr0 hrpi hstrip]
  ext z; simp only [Lup, P1, Aup, mem_union]; tauto

omit hrpi in
/-- The boundary loop of `Ldn`, first half: `kapR`, `aDR`, the inner ribbon edge. -/
def fDnA : ℝ → E2 :=
  Schoenflies.concatenate (Schoenflies.concatenate (lift kapR) (lift (aDR r))) (lift (GeneratorOutsideCutQuad.edge hr0 hstrip true))
omit hr0 hrpi hstrip in
/-- The boundary loop of `Ldn`, second half: `aDL`, `kapL`, then `semiD` backwards. -/
def fDnB (r : ℝ) : ℝ → E2 :=
  Schoenflies.concatenate (Schoenflies.concatenate (lift (aDL r)) (lift kapL)) (rev (lift semiD))
omit hrpi in
def fDn : ℝ → E2 := Schoenflies.concatenate (fDnA hr0 hstrip) (fDnB r)

omit hr0 hrpi hstrip in
theorem fDn_j1 : lift kapR 1 = lift (aDR r) 0 := by rw [lift_one, lift_zero, kapR_one, aDR_zero]
theorem fDn_j2 : Schoenflies.concatenate (lift kapR) (lift (aDR r)) 1 = lift (GeneratorOutsideCutQuad.edge hr0 hstrip true) 0 := by
  rw [Schoenflies.concatenate_one, lift_one, lift_zero, edge_true_zero hr0 hrpi hstrip]
omit hr0 hrpi hstrip in
theorem fDn_j3 : lift (aDL r) 1 = lift kapL 0 := by rw [lift_one, lift_zero, aDL_one, kapL_zero]
omit hr0 hrpi hstrip in
theorem fDn_j4 : Schoenflies.concatenate (lift (aDL r)) (lift kapL) 1 = rev (lift semiD) 0 := by
  rw [Schoenflies.concatenate_one, rev_zero, lift_one, lift_one, kapL_one, semiD_one]
omit hrpi in
theorem fDnA_zero : fDnA hr0 hstrip 0 = p3 := by
  rw [fDnA, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero, kapR_zero]; rfl
theorem fDnA_one : fDnA hr0 hstrip 1 = rp (aDL r 0) := by
  rw [fDnA, Schoenflies.concatenate_one, lift_one, edge_true_one hr0 hrpi hstrip]
omit hr0 hrpi hstrip in
theorem fDnB_zero : fDnB r 0 = rp (aDL r 0) := by
  rw [fDnB, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, lift_zero]
omit hr0 hrpi hstrip in
theorem fDnB_one : fDnB r 1 = p3 := by
  rw [fDnB, Schoenflies.concatenate_one, rev_one, lift_zero, semiD_zero]; rfl

theorem image_fDnA : fDnA hr0 hstrip '' unitInterval = eKR ∪ eADR r ∪ eET hr0 hstrip := by
  rw [fDnA, Schoenflies.image_concatenate (fDn_j2 hr0 hrpi hstrip), Schoenflies.image_concatenate fDn_j1,
    image_lift, image_lift, image_lift]; rfl

omit hr0 hrpi hstrip in
theorem image_fDnB : fDnB r '' unitInterval = eADL r ∪ eKL ∪ eSD := by
  rw [fDnB, Schoenflies.image_concatenate fDn_j4, Schoenflies.image_concatenate fDn_j3, image_rev,
    image_lift, image_lift, image_lift]; rfl

theorem pa_fDnA : PA (fDnA hr0 hstrip) := by
  have h1 : PA (Schoenflies.concatenate (lift kapR) (lift (aDR r))) := by
    refine PA.cat (PA.of_lift kapR_injective) (PA.of_lift (aDR_injective hr0 hrpi)) fDn_j1 ?_
    rw [image_lift, image_lift, lift_one, kapR_one]
    intro z hz hz'
    exact m_KR_portR dist_aDR hz hz'
  refine PA.cat h1 (PA.of_lift (GeneratorOutsideCutQuad.injective_edge hr0 hstrip true)) (fDn_j2 hr0 hrpi hstrip) ?_
  rw [Schoenflies.image_concatenate fDn_j1, image_lift, image_lift, image_lift, fDn_j2 hr0 hrpi hstrip, lift_zero,
    edge_true_zero hr0 hrpi hstrip]
  rintro z (hz | hz) hz'
  · exact (kapR_ne_edge' hr0 hstrip true hz hz').elim
  · exact m_ADR_ET hr0 hrpi hstrip hz hz'

theorem pa_fDnB : PA (fDnB r) := by
  have h1 : PA (Schoenflies.concatenate (lift (aDL r)) (lift kapL)) := by
    refine PA.cat (PA.of_lift (aDL_injective hr0 hrpi)) (PA.of_lift kapL_injective) fDn_j3 ?_
    rw [image_lift, image_lift, lift_one, aDL_one]
    intro z hz hz'
    exact m_KL_portL dist_aDL hz' hz
  refine PA.cat h1 (PA.of_lift semiD_injective).rev fDn_j4 ?_
  rw [Schoenflies.image_concatenate fDn_j3, image_rev, image_lift, image_lift, image_lift, fDn_j4, rev_zero, lift_one,
    semiD_one]
  rintro z (hz | hz) hz'
  · exact (semiD_not_Cn hr0 hstrip hz' (ADL_sub_Cn hr0 hstrip hz)).elim
  · exact m_SD_KL hz' hz

theorem loop_fDn : Schoenflies.IsLoop (fDn hr0 hstrip) := by
  have hA := pa_fDnA hr0 hrpi hstrip
  have hB := pa_fDnB hr0 hrpi hstrip
  refine Schoenflies.IsLoop.concatenate hA.cont hA.inj hB.cont hB.inj
    (by rw [fDnA_one hr0 hrpi hstrip, fDnB_zero]) (by rw [fDnB_one, fDnA_zero]) ?_
  rw [image_fDnA hr0 hrpi hstrip, image_fDnB, fDnA_zero, fDnA_one hr0 hrpi hstrip]
  rintro z ((hz | hz) | hz) ((hz' | hz') | hz')
  · exact (n_KR_portL dist_aDL hz hz').elim
  · exact (kapR_ne_kapL' hz hz').elim
  · exact Or.inl (m_SD_KR hz' hz)
  · exact (n_ports dist_aDR dist_aDL hz hz').elim
  · exact (n_KL_portR dist_aDR hz' hz).elim
  · exact (semiD_not_Cn hr0 hstrip hz' (ADR_sub_Cn hr0 hstrip hz)).elim
  · exact Or.inr (m_ET_ADL hr0 hrpi hstrip hz hz')
  · exact (kapL_ne_edge' hr0 hstrip true hz' hz).elim
  · exact (semiD_not_Cn hr0 hstrip hz' (ET_sub_Cn hr0 hstrip hz)).elim

theorem image_fDn : fDn hr0 hstrip '' unitInterval = Ldn hr0 hstrip := by
  rw [fDn, Schoenflies.image_concatenate (by rw [fDnA_one hr0 hrpi hstrip, fDnB_zero]), image_fDnA hr0 hrpi hstrip,
    image_fDnB]
  ext z; simp only [Ldn, A1, Adn, mem_union]; tauto

/-! ### The two cell maps -/

/-- **The lower-right torus cell onto the upper page cell**, with its exact boundary values. -/
theorem cell_up : ∃ F : E2 ≃ₜ E2,
    F '' closure (Schoenflies.inside Target.Lu) = closure (Schoenflies.inside (Lup hr0 hstrip)) ∧
    (∀ t ∈ unitInterval, F (lift Target.gIu t) = lift semiU t) ∧
    (∀ t ∈ unitInterval, F (Target.tK2 t) = lift kapL t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gBR t) = lift (aUL r) t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gRS t) = lift (GeneratorOutsideCutQuad.edge hr0 hstrip false) t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gTR t) = lift (aUR r) t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gK1 t) = lift kapR t) := by
  obtain ⟨F, hval, himg⟩ := exists_cell_map (loop_fUp hr0 hrpi hstrip) Target.loop_gUp
  rw [Target.image_gUp, image_fUp hr0 hrpi hstrip] at himg
  obtain ⟨hA, hB⟩ := pair_cat (Target.gUpA_one.trans Target.gUpB_zero.symm)
    ((fUpA_one (r := r)).trans (fUpB_zero hr0 hrpi hstrip).symm) hval
  obtain ⟨hA1, hA2⟩ := pair_cat Target.gUp_j2 fUp_j2 hA
  obtain ⟨hA11, hA12⟩ := pair_cat Target.gUp_j1 fUp_j1 hA1
  obtain ⟨hB1, hB2⟩ := pair_cat Target.gUp_j4 (fUp_j4 hr0 hstrip) hB
  obtain ⟨hB11, hB12⟩ := pair_cat Target.gUp_j3 (fUp_j3 hr0 hrpi hstrip) hB1
  exact ⟨F, himg, hA11, pair_rev hA12, pair_rev hA2, pair_rev hB11, pair_rev hB12, pair_rev hB2⟩

/-- **The upper-left torus cell onto the lower page cell**, with its exact boundary values; on the two cuts they are
those of `cell_up`. -/
theorem cell_dn : ∃ F : E2 ≃ₜ E2,
    F '' closure (Schoenflies.inside Target.Ld) = closure (Schoenflies.inside (Ldn hr0 hstrip)) ∧
    (∀ t ∈ unitInterval, F (lift Target.gK1 t) = lift kapR t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gTL t) = lift (aDR r) t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gLS t) = lift (GeneratorOutsideCutQuad.edge hr0 hstrip true) t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gBL t) = lift (aDL r) t) ∧
    (∀ t ∈ unitInterval, F (Target.tK2 t) = lift kapL t) ∧
    (∀ t ∈ unitInterval, F (lift Target.gId t) = lift semiD t) := by
  obtain ⟨F, hval, himg⟩ := exists_cell_map (loop_fDn hr0 hrpi hstrip) Target.loop_gDn
  rw [Target.image_gDn, image_fDn hr0 hrpi hstrip] at himg
  obtain ⟨hA, hB⟩ := pair_cat (Target.gDnA_one.trans Target.gDnB_zero.symm)
    ((fDnA_one hr0 hrpi hstrip).trans (fDnB_zero (r := r)).symm) hval
  obtain ⟨hA1, hA2⟩ := pair_cat Target.gDn_j2 (fDn_j2 hr0 hrpi hstrip) hA
  obtain ⟨hA11, hA12⟩ := pair_cat Target.gDn_j1 fDn_j1 hA1
  obtain ⟨hB1, hB2⟩ := pair_cat Target.gDn_j4 fDn_j4 hB
  obtain ⟨hB11, hB12⟩ := pair_cat Target.gDn_j3 fDn_j3 hB1
  exact ⟨F, himg, hA11, hA12, hA2, hB11, hB12, pair_rev hB2⟩

end source

end Poincare4D.ActualBoundaryPsi.OutsideCells
