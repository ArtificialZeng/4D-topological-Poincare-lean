import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateBlock

noncomputable section

/-! The actual full-dimensional 2/3--radial--3/2 construction and Alexander
family on the same finite-coordinate block. This consumes the constructed
identity extension and the accepted radial and joint-family operators. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Metric Topology

namespace MultiCoordinateBlock

/-- The same accepted full-R4 supported operator, applied to the actual
constructed identity extension. Both norm hypotheses remain in its retention law. -/
def supportedExtension (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) {C : ℝ}
    (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) : E4 ≃ₜ E4 :=
  let H := identityExtension I h hfix
  let hH := fun x => (identityExtension_bound I h hfix hb x).1
  ((H.rescale (2 / 3 : ℝ)).radialCompactification
    (H.norm_rescale_sub_le hH (2 / 3 : ℝ))).rescale (3 / 2 : ℝ)

/-- The complete selected-coordinate exteriors, hence their intersections
and boundary faces, survive the actual scaled radial and Alexander operations. -/
theorem supportedExtension_exteriors (I : Finset (Fin 4))
    (h : Block I ≃ₜ Block I) (hfix : ∀ x, x ∈ boundary I → h x = x)
    {C : ℝ} (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (i : Fin 4) (hi : i ∈ I) :
    EqOn (supportedExtension I h hfix hb) id {x | 1 ≤ |x i|} ∧
    EqOn (supportedExtension I h hfix hb).symm id {x | 1 ≤ |x i|} ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      EqOn ((supportedExtension I h hfix hb).rescale t) id {x | 1 ≤ |x i|} ∧
      EqOn ((supportedExtension I h hfix hb).rescale t).symm id {x | 1 ≤ |x i|} :=
  (identityExtension I h hfix).scaled_radial_alexander_coordinate_exterior
    (fun x => (identityExtension_bound I h hfix hb x).1) i 1
    (identityExtension_coordinate_exterior I h hfix i hi).1

theorem supportedExtension_preserves (I : Finset (Fin 4))
    (h : Block I ≃ₜ Block I) (hfix : ∀ x, x ∈ boundary I → h x = x)
    {C : ℝ} (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) :
    MapsTo (supportedExtension I h hfix hb) (carrier I) (carrier I) ∧
    MapsTo (supportedExtension I h hfix hb).symm (carrier I) (carrier I) :=
  mapsTo_block_of_fixed_exteriors I _
    (fun i hi => (supportedExtension_exteriors I h hfix hb i hi).1)

theorem supportedExtension_alexander_preserves (I : Finset (Fin 4))
    (h : Block I ≃ₜ Block I) (hfix : ∀ x, x ∈ boundary I → h x = x)
    {C : ℝ} (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (t : unitInterval) :
    MapsTo ((supportedExtension I h hfix hb).rescale t) (carrier I) (carrier I) ∧
    MapsTo ((supportedExtension I h hfix hb).rescale t).symm (carrier I) (carrier I) :=
  mapsTo_block_of_fixed_exteriors I _
    (fun i hi => (supportedExtension_exteriors I h hfix hb i hi).2.2 t t.property |>.1)

/-- Literal restriction of the actual Alexander homeomorphism to the same
closed block, with its actual inverse and exact inverse identities. -/
def alexander (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) {C : ℝ}
    (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (t : unitInterval) : Block I ≃ₜ Block I where
  toFun x := ⟨(supportedExtension I h hfix hb).rescale t x.1,
    (supportedExtension_alexander_preserves I h hfix hb t).1 x.property⟩
  invFun x := ⟨((supportedExtension I h hfix hb).rescale t).symm x.1,
    (supportedExtension_alexander_preserves I h hfix hb t).2 x.property⟩
  left_inv x := Subtype.ext (((supportedExtension I h hfix hb).rescale t).symm_apply_apply x.1)
  right_inv x := Subtype.ext (((supportedExtension I h hfix hb).rescale t).apply_symm_apply x.1)
  continuous_toFun := (((supportedExtension I h hfix hb).rescale t).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (((supportedExtension I h hfix hb).rescale t).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

@[simp] theorem alexander_apply (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) {C : ℝ}
    (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (t : unitInterval) (x : Block I) :
    (alexander I h hfix hb t x).1 = (supportedExtension I h hfix hb).rescale t x.1 := rfl

theorem continuous_radial_identityExtension {P : Type*} [TopologicalSpace P]
    (I : Finset (Fin 4)) (h : P → Block I ≃ₜ Block I)
    (hc : Continuous (fun q : P × Block I => h q.1 q.2))
    (hci : Continuous (fun q : P × Block I => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary I → h p x = x) {C : ℝ}
    (hb : ∀ p x, ‖(h p x).1 - x.1‖ ≤ C) :
    let H := fun p => identityExtension I (h p) (hfix p)
    let hH := fun p x => (identityExtension_bound I (h p) (hfix p) (hb p) x).1
    Continuous (fun q : P × E4 => (H q.1).radialCompactification (hH q.1) q.2) ∧
    Continuous (fun q : P × E4 => ((H q.1).radialCompactification (hH q.1)).symm q.2) := by
  intro H hH
  have he := continuous_identityExtension I h hc hci hfix
  exact ⟨Homeomorph.continuous_parametric_radialCompactification H he.1 hH,
    Homeomorph.continuous_parametric_radialCompactification_symm H he.2 hH⟩

theorem supportedExtension_family_spec {P : Type*} [TopologicalSpace P]
    (I : Finset (Fin 4)) (h : P → Block I ≃ₜ Block I)
    (hc : Continuous (fun q : P × Block I => h q.1 q.2))
    (hci : Continuous (fun q : P × Block I => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary I → h p x = x) {C : ℝ}
    (hb : ∀ p x, ‖(h p x).1 - x.1‖ ≤ C) :
    let G := fun p => supportedExtension I (h p) (hfix p) (hb p)
    Continuous (fun q : P × E4 => G q.1 q.2) ∧
    Continuous (fun q : P × E4 => (G q.1).symm q.2) ∧
    (∀ p, h p = Homeomorph.refl (Block I) → G p = Homeomorph.refl E4) ∧
    (∀ p, EqOn (G p) id (ball 0 3)ᶜ ∧ EqOn (G p).symm id (ball 0 3)ᶜ) ∧
    (∀ (p : P) (x : Block I), ‖x.1‖ ≤ 3 / 2 → ‖(h p x).1‖ ≤ 3 / 2 →
      G p x.1 = (h p x).1) := by
  intro G
  let H := fun p => identityExtension I (h p) (hfix p)
  let hH := fun p x => (identityExtension_bound I (h p) (hfix p) (hb p) x).1
  have he := continuous_identityExtension I h hc hci hfix
  obtain ⟨hg, hgi, hgid, hgout, hgcentral⟩ :=
    Homeomorph.parametric_radialCompactification_scale_three_halves_spec H he.1 he.2 hH
  refine ⟨hg, hgi, ?_, hgout, ?_⟩
  · intro p hp
    exact hgid p (identityExtension_refl I (h p) (hfix p) hp)
  · intro p x hx hhx
    have hnorm : ‖H p x.1‖ ≤ 3 / 2 := by
      rw [identityExtension_mem]
      exact hhx
    exact (hgcentral p x.1 hx hnorm).trans (identityExtension_mem I (h p) (hfix p) x)

/-- Joint parameter/time block homeomorphisms are constructed from the given
bounded side-fixed family, with no assumed whole-space lift or isotopy. -/
theorem parametric_alexander_spec {P : Type*} [TopologicalSpace P]
    (I : Finset (Fin 4)) (h : P → Block I ≃ₜ Block I)
    (hc : Continuous (fun q : P × Block I => h q.1 q.2))
    (hci : Continuous (fun q : P × Block I => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary I → h p x = x) {C : ℝ}
    (hb : ∀ p x, ‖(h p x).1 - x.1‖ ≤ C) :
    let A := fun p t => alexander I (h p) (hfix p) (hb p) t
    Continuous (fun q : P × unitInterval × Block I => A q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : P × unitInterval × Block I => (A q.1 q.2.1).symm q.2.2) ∧
    (∀ p, A p 0 = Homeomorph.refl (Block I)) ∧
    (∀ p t x, x ∈ boundary I → A p t x = x ∧ (A p t).symm x = x) ∧
    (∀ p t x, 3 ≤ ‖x.1‖ → A p t x = x ∧ (A p t).symm x = x) ∧
    (∀ p x, ‖x.1‖ ≤ 3 / 2 → ‖(h p x).1‖ ≤ 3 / 2 → A p 1 x = h p x) ∧
    (∀ p, h p = Homeomorph.refl (Block I) → ∀ t, A p t = Homeomorph.refl (Block I)) := by
  intro A
  let G := fun p => supportedExtension I (h p) (hfix p) (hb p)
  obtain ⟨hG, hGi, hGid, hGout, hGcentral⟩ := supportedExtension_family_spec I h hc hci hfix hb
  have hbound : ∀ p x, ‖G p x - x‖ ≤ 2 * 3 :=
    fun p => (G p).norm_sub_le_of_fixed_outside_ball (by norm_num) (hGout p).1
  have hcont := Homeomorph.continuous_parametric_rescale G hG hbound
  have hinv := Homeomorph.continuous_parametric_rescale_symm G hGi hbound
  have hinput : Continuous (fun q : P × unitInterval × Block I =>
      (q.1, (q.2.1.val, q.2.2.val))) :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  refine ⟨(hcont.comp hinput).subtype_mk _, (hinv.comp hinput).subtype_mk _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (G p).rescale (0 : ℝ) x.1 = x.1
    simp
  · intro p t x hx
    obtain ⟨i, hi, hx⟩ := hx
    have he := (supportedExtension_exteriors I (h p) (hfix p) (hb p) i hi).2.2 t t.property
    exact ⟨Subtype.ext (he.1 (by change 1 ≤ |x.1 i|; rw [hx])),
      Subtype.ext (he.2 (by change 1 ≤ |x.1 i|; rw [hx]))⟩
  · intro p t x hx
    have he := (G p).rescale_fixed_outside_ball_of_mem_Icc
      (by norm_num : (0 : ℝ) ≤ 3) (hGout p).1 t.property
    have hx' : x.1 ∈ (ball (0 : E4) 3)ᶜ := by
      simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
    exact ⟨Subtype.ext (he.1 hx'), Subtype.ext (he.2 hx')⟩
  · intro p x hx hhx
    apply Subtype.ext
    change (G p).rescale (1 : ℝ) x.1 = (h p x).1
    rw [Homeomorph.rescale_one]
    exact hGcentral p x hx hhx
  · intro p hp t
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (G p).rescale (t : ℝ) x.1 = x.1
    have hid : G p = Homeomorph.refl E4 := hGid p hp
    rw [hid, Homeomorph.rescale_refl]
    rfl

/-- The exact selected sets for the next two relative handle consumers. -/
def indexTwo : Finset (Fin 4) := {0, 1}
def indexThree : Finset (Fin 4) := {0, 1, 2}

abbrev IndexTwoBlock := Block indexTwo
abbrev IndexThreeBlock := Block indexThree

theorem indexTwo_card : indexTwo.card = 2 := by decide
theorem indexThree_card : indexThree.card = 3 := by decide

theorem indexTwo_selected_nonempty : indexTwo.Nonempty := ⟨0, by simp [indexTwo]⟩
theorem indexThree_selected_nonempty : indexThree.Nonempty := ⟨0, by simp [indexThree]⟩

theorem indexTwo_coordinates (x : E4) :
    x ∈ carrier indexTwo ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  simp [carrier, indexTwo]

theorem indexThree_coordinates (x : E4) :
    x ∈ carrier indexThree ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  simp [carrier, indexThree]

/-- Nonempty attaching sides are witnessed by an actual point, not an empty
boundary condition. -/
def boundaryPoint (I : Finset (Fin 4)) : Block I := ⟨fun _ => 1, by intro _ _; norm_num⟩

theorem boundary_nonempty (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (boundary I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  exact ⟨boundaryPoint I, i, hi, by norm_num [boundaryPoint]⟩

/-- Coordinate 3 remains a literal unbounded real coordinate for both
consumers; no extra dimensions or compact-source assumption are introduced. -/
def freeCoordinate (a : ℝ) : E4 := fun i => if i = 3 then a else 0

theorem indexTwo_freeCoordinate (a : ℝ) : freeCoordinate a ∈ carrier indexTwo := by
  rw [indexTwo_coordinates]
  norm_num [freeCoordinate]

theorem indexThree_freeCoordinate (a : ℝ) : freeCoordinate a ∈ carrier indexThree := by
  rw [indexThree_coordinates]
  norm_num [freeCoordinate]

/-- The identity family on the actual block satisfies every upstream input
hypothesis with the actual zero bound. -/
theorem identity_input_hypotheses (I : Finset (Fin 4)) :
    Continuous (fun q : Unit × Block I => (Homeomorph.refl (Block I)) q.2) ∧
    Continuous (fun q : Unit × Block I => (Homeomorph.refl (Block I)).symm q.2) ∧
    (∀ (_p : Unit) (x : Block I), x ∈ boundary I → (Homeomorph.refl (Block I)) x = x) ∧
    (∀ (_p : Unit) (x : Block I), ‖((Homeomorph.refl (Block I)) x).1 - x.1‖ ≤ (0 : ℝ)) := by
  exact ⟨continuous_snd, continuous_snd, fun _ _ _ => rfl, fun _ _ => by simp⟩

theorem indexTwo_inhabited_geometry : Nonempty IndexTwoBlock ∧ (boundary indexTwo).Nonempty :=
  ⟨block_nonempty indexTwo, boundary_nonempty indexTwo indexTwo_selected_nonempty⟩

theorem indexThree_inhabited_geometry : Nonempty IndexThreeBlock ∧ (boundary indexThree).Nonempty :=
  ⟨block_nonempty indexThree, boundary_nonempty indexThree indexThree_selected_nonempty⟩

/-- Named index-two consumer of the constructed operator; the given h may
mix all four coordinates in the interior. -/
theorem indexTwo_family {P : Type*} [TopologicalSpace P]
    (h : P → IndexTwoBlock ≃ₜ IndexTwoBlock)
    (hc : Continuous (fun q : P × IndexTwoBlock => h q.1 q.2))
    (hci : Continuous (fun q : P × IndexTwoBlock => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary indexTwo → h p x = x) {C : ℝ}
    (hb : ∀ p x, ‖(h p x).1 - x.1‖ ≤ C) :
    let A := fun p t => alexander indexTwo (h p) (hfix p) (hb p) t
    Continuous (fun q : P × unitInterval × IndexTwoBlock => A q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : P × unitInterval × IndexTwoBlock => (A q.1 q.2.1).symm q.2.2) ∧
    (∀ p t x, x ∈ boundary indexTwo → A p t x = x ∧ (A p t).symm x = x) := by
  have hs := parametric_alexander_spec indexTwo h hc hci hfix hb
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩

/-- Named index-three consumer, still in exactly the same four-dimensional
space, with one real direction outside the selected coordinates. -/
theorem indexThree_family {P : Type*} [TopologicalSpace P]
    (h : P → IndexThreeBlock ≃ₜ IndexThreeBlock)
    (hc : Continuous (fun q : P × IndexThreeBlock => h q.1 q.2))
    (hci : Continuous (fun q : P × IndexThreeBlock => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary indexThree → h p x = x) {C : ℝ}
    (hb : ∀ p x, ‖(h p x).1 - x.1‖ ≤ C) :
    let A := fun p t => alexander indexThree (h p) (hfix p) (hb p) t
    Continuous (fun q : P × unitInterval × IndexThreeBlock => A q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : P × unitInterval × IndexThreeBlock => (A q.1 q.2.1).symm q.2.2) ∧
    (∀ p t x, x ∈ boundary indexThree → A p t x = x ∧ (A p t).symm x = x) := by
  have hs := parametric_alexander_spec indexThree h hc hci hfix hb
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩

/-- The literal inclusion family is accepted by the whole construction and
is fixed at every time. The zero displacement estimate is proved here. -/
theorem inclusion_alexander (I : Finset (Fin 4)) (t : unitInterval) :
    alexander I (Homeomorph.refl (Block I)) (fun _ _ => rfl)
      (C := 0) (fun x => by simp) t = Homeomorph.refl (Block I) := by
  have hi := identity_input_hypotheses I
  have hs := parametric_alexander_spec I (fun _ : Unit => Homeomorph.refl (Block I))
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  exact hs.2.2.2.2.2.2 () rfl t

/-- A concrete index-two inclusion parameter, with all hypotheses
instantiated in the original four-dimensional block. -/
theorem indexTwo_inclusion_witness (t : unitInterval) :
    alexander indexTwo (Homeomorph.refl IndexTwoBlock) (fun _ _ => rfl)
      (C := 0) (fun x => by simp) t = Homeomorph.refl IndexTwoBlock :=
  inclusion_alexander indexTwo t

/-- A concrete index-three inclusion parameter in the same ambient R4. -/
theorem indexThree_inclusion_witness (t : unitInterval) :
    alexander indexThree (Homeomorph.refl IndexThreeBlock) (fun _ _ => rfl)
      (C := 0) (fun x => by simp) t = Homeomorph.refl IndexThreeBlock :=
  inclusion_alexander indexThree t

end MultiCoordinateBlock
