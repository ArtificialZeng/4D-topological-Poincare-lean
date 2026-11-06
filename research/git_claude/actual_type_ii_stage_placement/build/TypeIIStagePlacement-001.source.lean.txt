import TypeIIStagePlacementTarget
import TypeIIOriginalChild
import TypeIIDiskFramed

/-!
# CL-ACTUAL-TYPE-II-STAGE-PLACEMENT: proof

* On a prototype point of normal norm `≤ 2`, the placement is the original
  `stdPath T D v ∘ childChart ∘ mirrorIf (s ^^ true)`. On a disk-framed tube point `tubeChart (u, collarNormal u · z)`,
  the mirrored parameter is `diskParam (s ^^ true) (u, z)`. So the placement there is
  `stdPath T D v (childChart (diskParam _ (u, z))) = Fdisk (u, z)` (`old_comp_transition`).
* Injectivity on `{‖x.2.2‖ ≤ 2}`: `injective_stdPath`, `injective_childChart`, the involutive mirror, and the height
  is kept.
* `P '' spanBox 2 L w₀ = stageBox`: the disk-framed box chart is onto `spanBox` (`diskFramedBox_surjOn`), and
  `range Fdisk = range old`, since `J` is onto.
* The attaching circle and the intersection come from the proved `typeIIBoundaryPointwise_holds` and
  `typeII_inter_box`, through `Set.InjOn.image_inter`. Both the disk and the box lie in `{‖x.2.2‖ ≤ 2}`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIStagePlacement

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath injective_stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist diskParam diskTwistHomeo gaugeHomeo old_comp_transition)
open Poincare4D.ActualTypeIIDiskFramed (diskFramedBox boxModel)

/-! ### The mirror -/

theorem mirrorIf_involutive (m : Bool) (b : Parameters) : mirrorIf m (mirrorIf m b) = b := by
  cases m
  · rfl
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (starRingEnd ℂ) ((starRingEnd ℂ) (b.2 : ℂ)) = b.2
    exact Complex.conj_conj _

theorem injective_mirrorIf (m : Bool) : Function.Injective (mirrorIf m) := fun a b h => by
  rw [← mirrorIf_involutive m a, h, mirrorIf_involutive]

/-! ### The placement on the prototype region -/

/-- The spatial part of the placement, on coface parameters. -/
def place (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (b : Parameters) : Parameters :=
  stdPath T D (T.children D w).1
    (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
      (mirrorIf (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) b))

theorem injective_place (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Function.Injective (place T D w) :=
  (injective_stdPath T D _).comp
    ((Poincare4D.ActualDesignDatum.injective_childChart _ _).comp (injective_mirrorIf _))

theorem stagePlacement_of_le (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {x : Ambient} (h : ‖x.2.2‖ ≤ 2) :
    stagePlacement T D w x =
      ((place T D w (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩)).1, x.2.1,
        ((place T D w (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩)).2 : ℂ)) := by
  rw [stagePlacement, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- **Injective on the prototype region.** -/
theorem injOn_stagePlacement (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    InjOn (stagePlacement T D w) {x : Ambient | ‖x.2.2‖ ≤ 2} := by
  intro x hx x' hx' h
  rw [stagePlacement_of_le T D w hx, stagePlacement_of_le T D w hx'] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hp := injective_place T D w (Prod.ext h1 (Subtype.ext h3))
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hp
  exact Prod.ext hp.1 (Prod.ext h2 hp.2)

/-! ### The disk-framed box chart, placed -/

theorem mirrorIf_diskTube (m : Bool) (b : Parameters)
    (h : ‖(tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2‖ ≤ 2) :
    mirrorIf m ((tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).1,
      ⟨(tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2, mem_closedBall_zero_iff.2 h⟩) = diskParam m b := by
  cases m
  · rfl
  · rfl

theorem norm_diskTube_le (b : Parameters) : ‖(tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2‖ ≤ 2 := by
  have h : ‖collarNormal b.1 * (b.2 : ℂ)‖ ≤ 2 := by
    rw [norm_mul, norm_collarNormal, one_mul]
    exact mem_closedBall_zero_iff.1 b.2.property
  exact Poincare4D.BingShrinking.Whitehead.norm_tubeChart_le (u := b.1) h

theorem place_diskTube (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (b : Parameters)
    (h : ‖(tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2‖ ≤ 2) :
    place T D w ((tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).1,
      ⟨(tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2, mem_closedBall_zero_iff.2 h⟩) =
      stdPath T D (T.children D w).1
        (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
          (diskParam (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) b)) := by
  unfold place
  rw [mirrorIf_diskTube _ b h]

theorem stagePlacement_diskFramedBox (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L w₀ : ℝ)
    (b : Parameters) (y : ℝ) :
    stagePlacement T D w (diskFramedBox L w₀ (b.1, (b.2 : ℂ), y)) =
      ((stdPath T (D + 1) w (parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2)
          (diskTwist b))).1, L + w₀ * y,
        ((stdPath T (D + 1) w (parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2)
          (diskTwist b))).2 : ℂ)) := by
  have h' : ‖(diskFramedBox L w₀ (b.1, (b.2 : ℂ), y)).2.2‖ ≤ 2 := norm_diskTube_le b
  rw [stagePlacement_of_le T D w h', old_comp_transition, ← place_diskTube T D w b (norm_diskTube_le b)]
  rfl

/-! ### The prototype disk and box lie in the prototype region -/

theorem boxLift_mem_region {W L : ℝ} {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) :
    boxLift W L p ∈ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
  have hd : p ∈ spanDomain := hp.1
  have h2 : (boxLift W L p).2.2 = (spanMap p).2 := congrArg Prod.snd (boxLift_proj W L p)
  show ‖(boxLift W L p).2.2‖ ≤ 2
  rw [h2]
  linarith [norm_spanMap_snd_le hd.1]

theorem spanBox_subset_region (L w₀ : ℝ) : spanBox 2 L w₀ ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
  rintro x ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, hx⟩, -⟩
  have h2 : x.2.2 = (tubeChart (u, ζ)).2 := (congrArg Prod.snd hx).symm
  show ‖x.2.2‖ ≤ 2
  rw [h2]
  exact Poincare4D.BingShrinking.Whitehead.norm_tubeChart_le (u := u) (mem_closedBall_zero_iff.1 hζ)

/-! ### The main theorem -/

/-- **Items 1–3 of root review `dda0fe009` on the SAME original child** (frozen `stagePlacementTarget`). -/
theorem stagePlacement_holds : stagePlacementTarget := by
  intro T D w W w₀ hw hwW L
  let s := T.sign D (T.children D w).1 (T.children D w).2
  let J : Parameters ≃ₜ Parameters := diskTwistHomeo.trans (gaugeHomeo s)
  let Fdisk : Parameters → Parameters := stdPath T (D + 1) w ∘ J
  have hJ : ∀ b, J b = parameterGauge true s (diskTwist b) := fun _ => rfl
  have hF : ∀ b, Fdisk b = stdPath T (D + 1) w (J b) := fun _ => rfl
  -- the chart, placed
  have hchart : ∀ (b : Parameters) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      stagePlacement T D w (diskFramedBox L w₀ (b.1, (b.2 : ℂ), y)) =
        ((Fdisk b).1, L + w₀ * y, ((Fdisk b).2 : ℂ)) := fun b y _ =>
    stagePlacement_diskFramedBox T D w L w₀ b y
  -- the full-radius boundary point of the chart, placed
  have hpt : ∀ u : Real.Angle, stagePlacement T D w (diskFramedBox L w₀ (u, ((2 : ℝ) : ℂ), 0)) =
      ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) := by
    intro u
    have hc := hchart (u, two) 0 ⟨by norm_num, by norm_num⟩
    simp only [mul_zero, add_zero] at hc
    have e : ((2 : ℝ) : ℂ) = ((two : closedBall (0 : ℂ) 2) : ℂ) := by simp [two]
    rw [e]
    exact hc
  -- the attaching circle
  have hcirc : ∀ u : Real.Angle, stagePlacement T D w (boxLift W L (innerCircleMap 2 u)) =
      ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) := by
    intro u
    rw [(Poincare4D.ActualTypeIIDiskFramed.typeIIBoundaryPointwise_holds (R := 2) (by norm_num) le_rfl
      W L w₀ u).1, hpt]
  -- the box
  have hbox : stagePlacement T D w '' spanBox 2 L w₀ = stageBox T D w L w₀ := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨⟨u, z, y⟩, ⟨-, hz, hy⟩, rfl⟩ :=
        Poincare4D.ActualTypeIIDiskFramed.diskFramedBox_surjOn (R := 2) (L := L) hw hx'
      let b : Parameters := (u, ⟨z, hz⟩)
      have hc := hchart b y hy
      rw [show ((u, z, y) : Real.Angle × ℂ × ℝ) = (b.1, (b.2 : ℂ), y) from rfl, hc]
      refine ⟨⟨Fdisk b, ⟨J b, rfl⟩, rfl⟩, ?_, ?_⟩
      · show L - w₀ ≤ L + w₀ * y
        nlinarith [hy.1]
      · show L + w₀ * y ≤ L + w₀
        nlinarith [hy.2]
    · rintro ⟨⟨_, ⟨a, rfl⟩, hxa⟩, hl1, hl2⟩
      let b : Parameters := J.symm a
      let y : ℝ := (x.2.1 - L) / w₀
      have hy : y ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ hw]; linarith
        · rw [div_le_iff₀ hw]; linarith
      have hmem : (b.1, (b.2 : ℂ), y) ∈ boxModel 2 := ⟨trivial, b.2.property, hy⟩
      refine ⟨diskFramedBox L w₀ (b.1, (b.2 : ℂ), y),
        Poincare4D.ActualTypeIIDiskFramed.diskFramedBox_mem hw hmem, ?_⟩
      rw [hchart b y hy]
      have hFb : Fdisk b = stdPath T (D + 1) w a := by
        show stdPath T (D + 1) w (J (J.symm a)) = _
        rw [J.apply_symm_apply]
      have hl : L + w₀ * y = x.2.1 := by
        show L + w₀ * ((x.2.1 - L) / w₀) = x.2.1
        field_simp
        ring
      rw [hFb, hl]
      have e1 : (stdPath T (D + 1) w a).1 = x.1 := congrArg Prod.fst hxa
      have e2 : ((stdPath T (D + 1) w a).2 : ℂ) = x.2.2 := congrArg Prod.snd hxa
      exact Prod.ext e1 (Prod.ext rfl e2)
  refine ⟨J, Fdisk, hJ, hF, injOn_stagePlacement T D w, hbox, hchart, hcirc, ?_⟩
  -- the intersection
  have hsub1 : boxLift W L '' truncDisk 2 ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact boxLift_mem_region hp
  rw [← hbox, ← (injOn_stagePlacement T D w).image_inter hsub1 (spanBox_subset_region L w₀),
    Poincare4D.ActualTypeIIDiskFramed.typeII_inter_box (R := 2) (by norm_num) le_rfl hw hwW L, Set.image_image]
  ext x
  constructor
  · rintro ⟨⟨u, z, y⟩, ⟨-, hz, hy⟩, rfl⟩
    simp only [mem_singleton_iff] at hz hy
    subst hz
    subst hy
    exact ⟨u, (hpt u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(u, ((2 : ℝ) : ℂ), 0), ⟨trivial, rfl, rfl⟩, hpt u⟩

end Poincare4D.ActualTypeIIStagePlacement
