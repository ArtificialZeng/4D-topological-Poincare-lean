import I3VTwoMoveAttachHelper

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Sliding retraction and segment lifting for a cancelled half-handle arc -/

def arcBasePt {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (x : (X ∪ D : Set (W U))) : X := by
  classical
  exact if hx : x.val ∈ X then ⟨x.val, hx⟩
    else if (A.chart.symm ⟨x.val, x.property.resolve_left hx⟩).val ≤ 1 / 2 then A.left else A.right

def arcSlideVal {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (s : unitInterval) (x : (X ∪ D : Set (W U))) : W U := by
  classical
  exact if hx : x.val ∈ X then x.val
    else (A.chart (halfSlide s (A.chart.symm ⟨x.val, x.property.resolve_left hx⟩))).val

theorem arcSlideVal_mem {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (s : unitInterval) (x : (X ∪ D : Set (W U))) : arcSlideVal A s x ∈ X ∪ D := by
  classical
  unfold arcSlideVal
  split_ifs with hx
  · exact Or.inl hx
  · exact Or.inr (A.chart _).property

theorem arcSlideVal_zero {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (x : (X ∪ D : Set (W U))) : arcSlideVal A 0 x = x.val := by
  classical
  unfold arcSlideVal
  split_ifs with hx
  · rfl
  · rw [halfSlide_zero_left]
    exact congrArg Subtype.val (A.chart.apply_symm_apply ⟨x.val, x.property.resolve_left hx⟩)

theorem arcSlideVal_one {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (x : (X ∪ D : Set (W U))) : arcSlideVal A 1 x = (arcBasePt A x).val := by
  classical
  unfold arcSlideVal arcBasePt
  split_ifs with hx hu
  · rfl
  · have h0 : halfSlide 1 (A.chart.symm ⟨x.val, x.property.resolve_left hx⟩) = 0 := by
      dsimp [halfSlide]; rw [ite_eq_left_iff.mpr (fun h => (h hu).elim)]; apply Subtype.ext; simp
    rw [h0]; rfl
  · have h1 : halfSlide 1 (A.chart.symm ⟨x.val, x.property.resolve_left hx⟩) = 1 := by
      dsimp [halfSlide]; rw [ite_eq_right_iff.mpr (fun h => (hu h).elim)]; apply Subtype.ext; simp
    rw [h1]; rfl

theorem arcSlideVal_continuous_left {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (x : (X ∪ D : Set (W U))) : Continuous (fun s : unitInterval => arcSlideVal A s x) := by
  classical
  unfold arcSlideVal
  split_ifs with hx
  · exact continuous_const
  · have hsc : Continuous (fun s : unitInterval =>
        halfSlide s (A.chart.symm ⟨x.val, x.property.resolve_left hx⟩)) := by
      dsimp [halfSlide]
      split_ifs
      · exact Continuous.subtype_mk
          ((continuous_const.sub continuous_subtype_val).mul continuous_const) _
      · exact Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val) _
    exact continuous_subtype_val.comp (A.chart.continuous.comp hsc)

def arcConn {X D : Set (W U)} {s₀ : Side} (A : HalfArcAttachment X D s₀)
    (x : (X ∪ D : Set (W U))) : Path x ⟨(arcBasePt A x).val, Or.inl (arcBasePt A x).property⟩ :=
  ⟨⟨fun s => ⟨arcSlideVal A s x, arcSlideVal_mem A s x⟩,
    (arcSlideVal_continuous_left A x).subtype_mk _⟩,
    Subtype.ext (arcSlideVal_zero A x), Subtype.ext (arcSlideVal_one A x)⟩

theorem arc_union_segment_lifts {X D Y : Set (W U)} {s₀ : Side}
    (hX : IsClosed X) (hD : IsClosed D) (A : HalfArcAttachment X D s₀)
    (hXY : X ⊆ Y) (hDY : D ⊆ Y) (hArc : ArcHomotopicIntoOld A hXY hDY)
    {x y : (X ∪ D : Set (W U))} (p : Path x y)
    (hCase : (∀ t, (p t).val ≠ (A.chart ⟨1 / 2, by constructor <;> norm_num⟩).val) ∨
      (∀ t, (p t).val ∉ X)) :
    ∃ δ : Path (arcBasePt A x) (arcBasePt A y),
      ((((arcConn A x).symm.trans p).trans (arcConn A y)).map
          (inc (X ∪ D) Y (union_subset hXY hDY)).continuous).Homotopic
        (δ.map (inc X Y hXY).continuous) := by
  classical
  let XD : Set (W U) := X ∪ D
  let jXD : C(XD, Y) := inc XD Y (union_subset hXY hDY)
  let jX : C(X, Y) := inc X Y hXY
  let jD : C(D, Y) := inc D Y hDY
  let midU : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let mid : W U := (A.chart midU).val
  let U₁ : Set XD := {w | w.val ≠ mid}
  obtain ⟨γX, hγX⟩ := hArc
  rcases hCase with hp1 | hp2
  · have hSlideContU₁ : Continuous (fun q : unitInterval × U₁ =>
        (⟨arcSlideVal A q.1 q.2.val, arcSlideVal_mem A q.1 q.2.val⟩ : XD)) := by
      refine Continuous.subtype_mk ?_ _
      let LX : Set (unitInterval × U₁) := (fun q => q.2.val.val) ⁻¹' X
      let LD : Set (unitInterval × U₁) := (fun q => q.2.val.val) ⁻¹' D
      have hLX : IsClosed LX := hX.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have hLD : IsClosed LD := hD.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have hcX : ContinuousOn (fun q : unitInterval × U₁ => arcSlideVal A q.1 q.2.val) LX :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
          (fun q hq => by unfold arcSlideVal; exact dite_eq_left_of_eq_true (eq_true hq))
      have hcD : ContinuousOn (fun q : unitInterval × U₁ => arcSlideVal A q.1 q.2.val) LD := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hNe (q : LD) : (A.chart.symm ⟨q.val.2.val.val, q.property⟩).val ≠ 1 / 2 := by
          intro he
          have hEq : A.chart.symm ⟨q.val.2.val.val, q.property⟩ = midU := Subtype.ext he
          have hVal : q.val.2.val.val = mid := by
            have := congrArg (fun u => (A.chart u).val) hEq
            simpa only [A.chart.apply_symm_apply] using this
          exact q.val.2.property hVal
        let g : LD → W U := fun q =>
          (A.chart (halfSlide q.val.1 (A.chart.symm ⟨q.val.2.val.val, q.property⟩))).val
        have hgCont : Continuous g := by
          have hArg : Continuous (fun q : LD =>
              (q.val.1, (⟨A.chart.symm ⟨q.val.2.val.val, q.property⟩, hNe q⟩ : {u : unitInterval // u.val ≠ 1 / 2}))) :=
            (continuous_fst.comp continuous_subtype_val).prodMk
              ((A.chart.symm.continuous.comp
                ((continuous_subtype_val.comp (continuous_subtype_val.comp
                  (continuous_snd.comp continuous_subtype_val))).subtype_mk _)).subtype_mk _)
          exact continuous_subtype_val.comp (A.chart.continuous.comp (halfSlide_continuous_off_mid.comp hArg))
        refine hgCont.congr fun q => ?_
        dsimp [g]; unfold arcSlideVal
        split_ifs with hx
        · rcases (A.endpoints (A.chart.symm ⟨q.val.2.val.val, q.property⟩)).mp
              (by simpa only [A.chart.apply_symm_apply] using hx) with h0 | h1
          · rw [h0, halfSlide_zero_right]
            have := congrArg (fun u => (A.chart u).val) h0
            simpa only [A.chart.apply_symm_apply] using this.symm
          · rw [h1, halfSlide_one_right]
            have := congrArg (fun u => (A.chart u).val) h1
            simpa only [A.chart.apply_symm_apply] using this.symm
        · rfl
      have hCovU : LX ∪ LD = univ := eq_univ_of_forall fun q => q.2.val.property
      have hh := hcX.union_of_isClosed hcD hLX hLD
      rwa [hCovU, continuousOn_univ] at hh
    let pU : C(unitInterval, U₁) := ⟨fun t => ⟨p t, hp1 t⟩, p.continuous.subtype_mk _⟩
    let Hsq : C(unitInterval × unitInterval, XD) :=
      ⟨fun z => ⟨arcSlideVal A z.1 (p z.2), arcSlideVal_mem A z.1 (p z.2)⟩,
        hSlideContU₁.comp (continuous_fst.prodMk (pU.continuous.comp continuous_snd))⟩
    have hBotIn (t : unitInterval) : arcSlideVal A 1 (p t) ∈ X :=
      arcSlideVal_one A (p t) ▸ (arcBasePt A (p t)).property
    let botX : Path (arcBasePt A x) (arcBasePt A y) :=
      ⟨⟨fun t => ⟨arcSlideVal A 1 (p t), hBotIn t⟩,
        (continuous_subtype_val.comp (Hsq.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
        Subtype.ext ((arcSlideVal_one A (p 0)).trans (congrArg (fun w => (arcBasePt A w).val) p.source)),
        Subtype.ext ((arcSlideVal_one A (p 1)).trans (congrArg (fun w => (arcBasePt A w).val) p.target))⟩
    let botXD : Path (⟨(arcBasePt A x).val, Or.inl (arcBasePt A x).property⟩ : XD)
        (⟨(arcBasePt A y).val, Or.inl (arcBasePt A y).property⟩ : XD) :=
      botX.map (inc X XD subset_union_left).continuous
    have hSq := square_homotopy_to_boundary p botXD (arcConn A x) (arcConn A y) Hsq
      (fun t => Subtype.ext (arcSlideVal_zero A (p t))) (fun _ => rfl)
      (fun s => Subtype.ext (congrArg (arcSlideVal A s) p.source))
      (fun s => Subtype.ext (congrArg (arcSlideVal A s) p.target))
    obtain ⟨F⟩ := hSq
    have hEnd : botXD.map jXD.continuous = botX.map jX.continuous := Path.ext rfl
    exact ⟨botX, ⟨(F.map jXD).cast rfl hEnd⟩⟩
  · have hx2 : x.val ∉ X := p.source ▸ hp2 0
    have hy2 : y.val ∉ X := p.target ▸ hp2 1
    let xD : D := ⟨x.val, x.property.resolve_left hx2⟩
    let yD : D := ⟨y.val, y.property.resolve_left hy2⟩
    have hEndD (w : XD) (hw : w.val ∉ X) : (arcBasePt A w).val ∈ D := by
      unfold arcBasePt; rw [dite_eq_right_of_eq_false (eq_false hw)]
      split_ifs
      · exact (A.chart 0).property
      · exact (A.chart 1).property
    have hSlideD (w : XD) (hw : w.val ∉ X) (s : unitInterval) : arcSlideVal A s w ∈ D := by
      unfold arcSlideVal; rw [dite_eq_right_of_eq_false (eq_false hw)]
      exact (A.chart (halfSlide s (A.chart.symm ⟨w.val, w.property.resolve_left hw⟩))).property
    let connD (w : XD) (hw : w.val ∉ X) :
        Path (⟨w.val, w.property.resolve_left hw⟩ : D) (⟨(arcBasePt A w).val, hEndD w hw⟩ : D) :=
      ⟨⟨fun s => ⟨arcSlideVal A s w, hSlideD w hw s⟩,
        (arcSlideVal_continuous_left A w).subtype_mk (hSlideD w hw)⟩,
        Subtype.ext (arcSlideVal_zero A w), Subtype.ext (arcSlideVal_one A w)⟩
    let pD : Path xD yD :=
      ⟨⟨fun t => ⟨(p t).val, (p t).property.resolve_left (hp2 t)⟩,
          (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg (fun w : XD => w.val) p.source),
        Subtype.ext (congrArg (fun w : XD => w.val) p.target)⟩
    let compD : Path (⟨(arcBasePt A x).val, hEndD x hx2⟩ : D) (⟨(arcBasePt A y).val, hEndD y hy2⟩ : D) :=
      ((connD x hx2).symm.trans pD).trans (connD y hy2)
    have hCompEq : (((arcConn A x).symm.trans p).trans (arcConn A y)).map jXD.continuous =
        compD.map jD.continuous := by
      apply Path.ext; funext t; apply Subtype.ext
      change ((((arcConn A x).symm.trans p).trans (arcConn A y)) t).val = (compD t).val
      dsimp only [compD]
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    let ux := A.chart.symm xD
    let uy := A.chart.symm yD
    have hBaseX : arcBasePt A x = if ux.val ≤ 1 / 2 then A.left else A.right := by
      unfold arcBasePt; rw [dite_eq_right_of_eq_false (eq_false hx2)]
    have hBaseY : arcBasePt A y = if uy.val ≤ 1 / 2 then A.left else A.right := by
      unfold arcBasePt; rw [dite_eq_right_of_eq_false (eq_false hy2)]
    let αD : Path (A.chart 0) (A.chart 1) := ⟨⟨fun t => A.chart t, A.chart.continuous⟩, rfl, rfl⟩
    let αY : Path (jX A.left) (jX A.right) :=
      ⟨⟨fun t => ⟨(A.chart t).val, hDY (A.chart t).property⟩,
        (continuous_subtype_val.comp A.chart.continuous).subtype_mk _⟩, rfl, rfl⟩
    rw [hCompEq]
    by_cases hux : ux.val ≤ 1 / 2 <;> by_cases huy : uy.val ≤ 1 / 2
    · have hbx : arcBasePt A x = A.left := by rw [hBaseX]; split_ifs; rfl
      have hby : arcBasePt A y = A.left := by rw [hBaseY]; split_ifs; rfl
      refine ⟨(Path.refl A.left).cast hbx hby, ?_⟩
      exact Nonempty.elim (halfArc_paths_homotopic A compD
        ((Path.refl (A.chart 0)).cast (Subtype.ext (congrArg (fun w : X => w.val) hbx))
          (Subtype.ext (congrArg (fun w : X => w.val) hby)))) fun F =>
        ⟨(F.map jD).cast rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩
    · have hbx : arcBasePt A x = A.left := by rw [hBaseX]; split_ifs; rfl
      have hby : arcBasePt A y = A.right := by rw [hBaseY]; split_ifs; rfl
      refine ⟨γX.cast hbx hby, ?_⟩
      exact Nonempty.elim (halfArc_paths_homotopic A compD
        (αD.cast (Subtype.ext (congrArg (fun w : X => w.val) hbx))
          (Subtype.ext (congrArg (fun w : X => w.val) hby)))) fun F =>
        Nonempty.elim hγX fun G =>
          Path.Homotopic.trans
            (p₁ := αY.cast (congrArg jX hbx) (congrArg jX hby))
            ⟨(F.map jD).cast rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩
            ⟨(G.pathCast (congrArg jX hbx) (congrArg jX hby)).cast
              rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩
    · have hbx : arcBasePt A x = A.right := by rw [hBaseX]; split_ifs; rfl
      have hby : arcBasePt A y = A.left := by rw [hBaseY]; split_ifs; rfl
      refine ⟨γX.symm.cast hbx hby, ?_⟩
      exact Nonempty.elim (halfArc_paths_homotopic A compD
        (αD.symm.cast (Subtype.ext (congrArg (fun w : X => w.val) hbx))
          (Subtype.ext (congrArg (fun w : X => w.val) hby)))) fun F =>
        Nonempty.elim hγX.symm₂ fun G =>
          Path.Homotopic.trans
            (p₁ := αY.symm.cast (congrArg jX hbx) (congrArg jX hby))
            ⟨(F.map jD).cast rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩
            ⟨(G.pathCast (congrArg jX hbx) (congrArg jX hby)).cast
              rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩
    · have hbx : arcBasePt A x = A.right := by rw [hBaseX]; split_ifs; rfl
      have hby : arcBasePt A y = A.right := by rw [hBaseY]; split_ifs; rfl
      refine ⟨(Path.refl A.right).cast hbx hby, ?_⟩
      exact Nonempty.elim (halfArc_paths_homotopic A compD
        ((Path.refl (A.chart 1)).cast (Subtype.ext (congrArg (fun w : X => w.val) hbx))
          (Subtype.ext (congrArg (fun w : X => w.val) hby)))) fun F =>
        ⟨(F.map jD).cast rfl (Path.ext (funext fun _ => Subtype.ext rfl))⟩

end Poincare4D.H1.Handle.I3V
