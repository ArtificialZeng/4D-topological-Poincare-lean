import H345LeavesR4
import H3XR5Nonvacuity
import H3XTrappedMiddle
import R11FReferencePairingR3
import H345SanityR3
import H345CompareR2
import R11FTrapChecksR3

/-! Exact statements tested on the R4 certificate and inhabited component
checks. The component witnesses have their own ambient spaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345.R4

open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5Port H2R5PortBridge
open H1.Handle.H1F H3 H3X H7S Poincare4D.R11F.R3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}
  {C : H2Read O labels} {K : H3Family seed labels}

def Active (I : H345CertificateR4 C K) : Prop :=
  ∃ i, Nonempty (Fin (I.middle.Bconstructed (i+1)).count)

abbrev selectedBeltWorld (I : H345CertificateR4 C K) := beltWorld I.h3 I.h4

def HasMovedPlus (I : H345CertificateR4 C K) : Prop :=
  ∃ (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2),
    plusSource (selectedBeltWorld I) I.h5.b i c s ≠ (selectedBeltWorld I).rawA i c s

def LiveActiveModel (C : H2Read O labels) (K : H3Family seed labels) :=
  {I : H345CertificateR4 C K // Active I ∧ HasMovedPlus I}

/-- At the model's selected H1 output the H2 checks are on its same layout. -/
theorem h2_at_output_of_active_model (M : LiveActiveModel C K) :
    H2LeavesAtR2 O labels ∧ H345LeavesR4 C K :=
  ⟨⟨C.frame, C.checked, C.c3⟩, ⟨M.val⟩⟩

/-- R3's reflection uses the universal read of IDENT. At an active R4
witness it cannot be added to the selected IDENT check. -/
theorem active_R4_excludes_R3_export (I : H345CertificateR4 C K) (ha : Active I) :
    ¬ H345.R3.ExportChecks I.joint := by
  apply old_R3_checks_impossible_at_active_R5 I.toAccepted
  obtain ⟨i, ⟨j⟩⟩ := ha
  exact ⟨i, Nat.zero_lt_of_lt j.isLt⟩

theorem active_R4_excludes_legacy_compare (I : H345CertificateR4 C K)
    (h : Active I) (Q : JointExportR4 C.blueprint) : ¬ H2F.CompareTargetR2 Q := by
  intro compare
  obtain ⟨i, ⟨j⟩⟩ := h
  exact (H345.R2.joint_compare_has_no_handles Q compare).false
    (hB3 C.blueprint.core (i+1) ((I.h3.a.bsys (i+1)).cover.pair j).k)

theorem actual_moved_plus_clear (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2) :
    plusSource (selectedBeltWorld I) I.h5.b i c s ∉ (selectedBeltWorld I).obstacles i :=
  plusSource_clear (selectedBeltWorld I) I.h5.b i c s

theorem actual_moved_plus_hits (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2) :
    I.joint.flow.flow.map ((I.h5.belts.plus i c).time s)
      (plusSource (selectedBeltWorld I) I.h5.b i c s) ∈ I.h3.T.M2 i :=
  I.h5.plus_hits_common_level i c s

def actualPlusAlongFlow (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) :
    AlongFlow I.joint.flow.flow (plusSource (selectedBeltWorld I) I.h5.b i c)
      (I.h5.belts.belt i (Sum.inr (Sum.inl c))) :=
  TransportSegment.toAlongFlow (I.h5.belts.plus i c)

def actualMinusAlongFlow (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).M i) :
    AlongFlow I.joint.flow.flow (minusSource (selectedBeltWorld I) I.h5.b i c)
      (I.h5.belts.belt i (Sum.inr (Sum.inr c))) :=
  TransportSegment.toAlongFlow (I.h5.belts.minus i c)

/-- The signed plus window and the H3d B height read have a joint
constraint. A populated B target cannot start on the wrong side of the
window, because the inverse whole B endpoint preserves that very N7. -/
theorem signed_plus_source_height (I : H345CertificateR4 C K)
    (i : ℕ) (j : Fin (I.middle.Bconstructed i).count)
    (c : (selectedBeltWorld I).P i) (s : Sphere2) :
    H3.dir i * ((I.h3.J.Bmorse i j).targetHeight -
      (I.compatibleH5.h5.windows.plus_window i c).levelHeight) ≤ 0 := by
  let G := selectedBeltWorld I
  let L := I.compatibleH5.h5.windows.plus_window i c
  let x := plusSource G I.h5.b i c s
  have hraw : G.rawA i c s ∈ I.h3.T.N i 7 :=
    ((I.h3.a.bsys i).a ((I.h3.a.ksrc i).plusIndex c) s).property
  have hlevel : (I.h5.b.Bmove i).map 1 '' (I.h3.T.N i 7) = I.h3.T.N i 7 :=
    I.live.level i 1
  have hm : G.rawA i c s ∈ (I.h5.b.Bmove i).map 1 '' (I.h3.T.N i 7) := by
    rw [hlevel]
    exact hraw
  obtain ⟨z, hz, hzm⟩ := hm
  have hxz : x = z :=
    ((I.h5.b.Bmove i).map 1).symm_apply_eq.mpr hzm.symm
  have hx : x ∈ I.h3.T.N i 7 := hxz.symm ▸ hz
  have hh := (I.h3.J.Bmorse i j).target_level ⟨x,hx⟩
  rw [I.h3.d.base.B_flow i j] at hh
  change I.joint.flow.flow.height x = (I.h3.J.Bmorse i j).targetHeight at hh
  have ht : L.band.trace (0,s) = x := by
    rw [L.band.trace_eq]
    change G.flow.map (0 * L.band.duration s) x = x
    rw [zero_mul]
    exact I.joint.flow.flow.zero _ (I.joint.flow.domain_zero _)
  have hb := ((L.band.bracket s).resolve_left (actual_moved_plus_clear I i c s)).1
  rw [L.score_read 0 s, ht] at hb
  change H3.dir i * (I.joint.flow.flow.height x - L.levelHeight) ≤ 0 at hb
  rw [hh] at hb
  exact hb

/-- A trap on the old raw source forces the repaired source to move. -/
theorem raw_plus_trap_forces_motion (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2)
    (trap : ∀ t : ℝ, I.joint.flow.flow.map t ((selectedBeltWorld I).rawA i c s) ∉ I.h3.T.M2 i) :
    plusSource (selectedBeltWorld I) I.h5.b i c s ≠ (selectedBeltWorld I).rawA i c s := by
  intro h
  have hit := actual_moved_plus_hits I i c s
  rw [h] at hit
  exact trap _ hit

theorem raw_obstacle_forces_motion (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2)
    (cross : (selectedBeltWorld I).rawA i c s ∈ (selectedBeltWorld I).obstacles i) :
    plusSource (selectedBeltWorld I) I.h5.b i c s ≠ (selectedBeltWorld I).rawA i c s :=
  fun h => actual_moved_plus_clear I i c s (h.symm ▸ cross)

/-- A literal raw crossing on an active selected certificate suffices for
the extra moved-start check of the model. -/
theorem live_active_nonempty_R4_of_raw_crossing (I : H345CertificateR4 C K) (h : Active I)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : Sphere2)
    (cross : (selectedBeltWorld I).rawA i c s ∈ (selectedBeltWorld I).obstacles i) :
    Nonempty (LiveActiveModel C K) :=
  ⟨⟨I, h, i, c, s, raw_obstacle_forces_motion I i c s cross⟩⟩

/-- Exact H3a obstruction before any choice of a B move: a retained original
plus point in a complete regular forward trap below the entire M1 section. -/
theorem selected_plus_excludes_retained_trap (I : H345CertificateR4 C K)
    (i : ℕ) (j : Fin (C.blueprint.core.raw.Bhandles i).two) (s : Sphere2)
    (hoff : ((I.h3.a.bsys i).a j s).val ∉ (I.h3.a.bsys i).dTubes)
    (w : W U)
    (orb : CompleteRegularOrbit I.joint.flow ((I.h3.a.bsys i).a j s).val)
    (lim : Tendsto (fun t : ℝ => I.joint.flow.flow.map t ((I.h3.a.bsys i).a j s).val)
      atTop (nhds w))
    (cont : ContinuousAt I.joint.flow.flow.height w)
    (sep : ∀ x ∈ I.h3.T.M1 i, I.joint.flow.flow.height w ≤ I.joint.flow.flow.height x) : False :=
  no_selected_provenance_of_trapped_kept_a I.h3.a i j s hoff w orb lim cont sep I.h3.prov.1

/-- The old raw-source trap is allowed only where the selected surgery
removes that raw point and the full B motion has room to change it. -/
theorem raw_trap_requires_surgery_and_support (I : H345CertificateR4 C K)
    (T : H345.R3.ForwardTrappedPlus I.h3) :
    let a := I.h3.a.ksrc T.i
    let x := ((I.h3.a.bsys T.i).a (a.plusIndex T.c) T.s).val
    x ∈ (I.h3.a.bsys T.i).dTubes ∧ x ∈ (I.h5.b.Bmove T.i).support := by
  dsimp only
  let x := ((I.h3.a.bsys T.i).a ((I.h3.a.ksrc T.i).plusIndex T.c) T.s).val
  have orb : CompleteRegularOrbit I.joint.flow x := ⟨T.noncritical,T.domain,T.orbit⟩
  constructor
  · by_contra hn
    exact selected_plus_excludes_retained_trap I T.i ((I.h3.a.ksrc T.i).plusIndex T.c) T.s
      hn T.limit orb T.tends T.continuous_height (fun y hy => T.separates y (I.h3.T.M1inM2 T.i hy))
  · by_contra hn
    have trap : ∀ t : ℝ, I.joint.flow.flow.map t x ∉ I.h3.T.M2 T.i :=
      no_finite_target_of_trapped_orbit orb T.tends T.continuous_height T.separates
    have hfixed : (I.h5.b.Bmove T.i).map 1 x = x :=
      (I.h5.b.Bmove T.i).fixed_outside 1 x hn
    have hinverse : plusSource (selectedBeltWorld I) I.h5.b T.i T.c T.s = x :=
      ((I.h5.b.Bmove T.i).map 1).symm_apply_eq.mpr hfixed.symm
    exact raw_plus_trap_forces_motion I T.i T.c T.s trap hinverse

/-- H3d is already inconsistent at this populated slot if the same N7
contains both ends of a positive regular segment of its exported flow. -/
theorem selected_target_excludes_regular_return (I : H345CertificateR4 C K)
    (i : ℕ) (j : Fin (I.middle.Bconstructed i).count)
    (x : I.middle.N i 7) (t : ℝ) (ht : 0 < t)
    (dom : (t,x.val) ∈ I.joint.flow.flow.domain)
    (reg : x.val ∉ criticalSet C.blueprint)
    (back : I.joint.flow.flow.map t x.val ∈ I.middle.N i 7) : False :=
  (no_package_of_B_target_segment (I := exportInput C I.joint I.checked)
    (T := I.middle) i j x t ht dom reg back).false I.toAccepted

/-- The characteristic middle on the part fixed by the H2 opening. -/
abbrev FixedCharacteristicMiddle (C : H2Read O labels) (i : ℕ) :=
  let E := (C.blueprint.Bexport i).canonical
  {x : E.spaces.X // x ∈ E.triad.filtration.threeLayer.inclusion ''
    E.triad.filtration.middleFaces.upper ∧ x ∈ E.handleSupport}

/-- At a populated B slot, H3d forces even the original characteristic
middle marks to have one canonical height. The regular middle alone
does not suffice, because H3 includes the unchanged characteristic marks. -/
theorem active_B_characteristic_height_constant (I : H345CertificateR4 C K)
    (i : ℕ) (j : Fin (I.middle.Bconstructed i).count) (p q : FixedCharacteristicMiddle C i) :
    (C.blueprint.Bexport i).canonical.triad.regular.height p.val =
      (C.blueprint.Bexport i).canonical.triad.regular.height q.val := by
  let E := C.blueprint.Bexport i
  have hn (x : FixedCharacteristicMiddle C i) : E.canonical.final x.val ∈ I.middle.N i 7 := by
    apply I.middle.Bmiddle_in i
    rw [show (C.blueprint.core.raw.Bhandles i).middle = E.equivalence.middleLevel from E.middle_eq]
    exact ⟨x.val, x.property.1, E.equivalence.push_fixed 1 x.val x.property.2⟩
  have hh := active_B_target_is_level I.toAccepted i j
    ⟨E.canonical.final p.val, hn p⟩ ⟨E.canonical.final q.val, hn q⟩
  change I.joint.flow.flow.height (E.canonical.final p.val) =
    I.joint.flow.flow.height (E.canonical.final q.val) at hh
  rw [I.joint.flow.B_height i p.val, I.joint.flow.B_height i q.val] at hh
  have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
  exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (I.joint.flow.Bscale_pos i)))
    (add_left_cancel hh)

theorem live_empty_at_nonconstant_characteristic
    (i : ℕ) (p q : FixedCharacteristicMiddle C i)
    (hne : (C.blueprint.Bexport i).canonical.triad.regular.height p.val ≠
      (C.blueprint.Bexport i).canonical.triad.regular.height q.val) :
    IsEmpty {I : H345CertificateR4 C K // Nonempty (Fin (I.middle.Bconstructed i).count)} :=
  ⟨fun I => I.property.elim (fun j => hne (active_B_characteristic_height_constant I.val i j p q))⟩

/-- An R4 live exchange on an original realization still needs unbounded
carrier support. The estimate is independent of H3, H4 and belts. -/
theorem r4_exchange_populated_unbounded (I : H345CertificateR4 C K)
    (X : ExchangeFamily I.live.source) (cover : AmbientCoverLeaf X) (bound : ℕ) :
    ∃ i, bound ≤ i ∧ (X i).triad.carrier.Nonempty := by
  by_contra! h
  exact H345.R3.no_cover_of_eventually_empty seed X bound h cover

theorem selected_ident_component_nonempty :
    ∃ s : Bool → ℤ, minimalIdentified s :=
  selected_ident_inhabited

theorem moved_belt_component_nonempty :
    ∃ out : H5OutputR3 Reference.world,
      plusSource Reference.world out.b 0 () Reference.north ≠ Reference.rawPlus Reference.north ∧
      (∀ t : ℝ, Reference.modelMap t (Reference.rawPlus Reference.north) ∉ Reference.commonLevel) := by
  obtain ⟨out, hm, _, htrap, _, _⟩ := Reference.active_reference_h5OutputR3
  exact ⟨out, hm, htrap⟩

theorem oriented_exchange_component_nonempty :
    H7S.R3.H67Leaves H7S.Model.threeChunkSource ∧
      ∀ i < 3, (exchangedTriads H7S.R3.Model.threeChunkFamily i).carrier.Nonempty :=
  ⟨H7S.R3.Model.h67Leaves_populated_seams.1, H7S.R3.Model.h67Leaves_populated_seams.2.1⟩

theorem whitney_phase_moves_active_hit (I : H345CertificateR4 C K)
    (i : ℕ) (j : Fin (I.middle.Bconstructed i).count) :
    let bs := I.h3.a.bsys i
    let p := bs.cover.pair j
    (I.h5.b.whitney i).map 1 (bs.a p.j p.first.y).val ≠ (bs.a p.j p.first.y).val := by
  dsimp only
  let bs := I.h3.a.bsys i
  let p := bs.cover.pair j
  let raw := ((C.blueprint.core.raw.Bhandles i).descending p.k p.first.x).val
  let y := (bs.a p.j p.first.y).val
  have hc : (bs.casson.map 1) raw = y := by
    change bs.casson.map 1 ((C.blueprint.core.raw.Bhandles i).descending p.k p.first.x).val =
      (bs.a p.j p.first.y).val
    rw [← bs.d_eq p.k p.first.x]
    exact congrArg Subtype.val p.first.equal
  have hr : raw ∈ (I.h3.T.withPostPass I.h3.X).Bdescending i p.k :=
    ⟨_, ⟨p.first.x, rfl⟩, rfl⟩
  have hy : y ∈ (I.h3.T.withPostPass I.h3.X).Bascending i p.j := by
    exact ⟨_, ⟨p.first.y, rfl⟩, (bs.a_eq p.j p.first.y).symm⟩
  have h1 : secondHalf (1 : unitInterval) = 1 := Subtype.ext (by norm_num [secondHalf])
  have hphase := I.h5.b.half_whitney i (1 : unitInterval) raw
  change (I.h5.b.Bmove i).map (secondHalf (1 : unitInterval)) raw =
    (I.h5.b.whitney i).map 1 (bs.casson.map 1 raw) at hphase
  rw [h1, hc] at hphase
  intro hfixed
  exact disjoint_left.mp (I.h5.b.offB i p.k p.j) ⟨raw, hr, hphase.trans hfixed⟩ hy

theorem moved_plus_has_no_signed_trap (I : H345CertificateR4 C K)
    (i : ℕ) (c : (selectedBeltWorld I).P i) (s : CompactTriadInterface.Sphere2)
    (w : W U) :
    ¬ ForwardTrap I.joint.flow (I.h3.T.M2 i)
      (plusSource (selectedBeltWorld I) I.h5.b i c s) w ∧
    ¬ BackwardTrap I.joint.flow (I.h3.T.M2 i)
      (plusSource (selectedBeltWorld I) I.h5.b i c s) w := by
  exact ⟨fun h => h.no_section _ (actual_moved_plus_hits I i c s),
    fun h => h.no_section _ (actual_moved_plus_hits I i c s)⟩

end Poincare4D.H345.R4
