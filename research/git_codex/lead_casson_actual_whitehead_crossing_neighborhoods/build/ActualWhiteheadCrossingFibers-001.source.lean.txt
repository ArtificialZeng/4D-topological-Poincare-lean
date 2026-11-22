import ActualWhiteheadCrossingBase

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

def originalCrossingBase (u δ : ℝ) : Set (Real.Angle × ℝ) :=
  crossingBaseWrite u '' crossingOpenSquare δ

theorem originalCrossingBase_open (u δ : ℝ) : IsOpen (originalCrossingBase u δ) := by
  have hid : IsOpenMap (id : ℝ → ℝ) := by intro s hs; rwa [image_id]
  have h : IsOpenMap annularChartRead := isOpenMap_angleRead.prodMap hid
  exact (h.comp (crossingStraighten u).symm.isOpenMap) _ (isOpen_Ioo.prod isOpen_Ioo)

theorem originalCrossingBases_disjoint {b : Bool} {d₁ d₂ : ℝ}
    (h₁ : OriginalCrossingRoom b 1 d₁) (h₂ : OriginalCrossingRoom b (-1) d₂) :
    Disjoint (originalCrossingBase 1 d₁) (originalCrossingBase (-1) d₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hy := congrArg Prod.snd he
  change q.2+(-1)/8 = p.2+1/8 at hy
  have hL : -d₁ < p.2 := hp.2.1
  have hU : q.2 < d₂ := hq.2.2
  linarith [h₁.small,h₂.small]

def crossingStraightSource (u x : ℝ) : Real.Angle :=
  (annularStraightPhase u (annularCrossPhase+x) : Real.Angle)

def crossingHookArgument (u y : ℝ) : ℝ := Real.arcsin (4*(y+u/8))

def crossingHookSource (u y : ℝ) : Real.Angle :=
  (annularHookPhase (crossingHookArgument u y) : Real.Angle)

theorem crossingStraightSource_center (u : ℝ) :
    crossingStraightSource u 0 = (annularStraightPhase u annularCrossPhase : Real.Angle) := by
  simp [crossingStraightSource]

theorem crossingHookSource_center {u : ℝ} (hu : u = 1 ∨ u = -1) :
    crossingHookSource u 0 = (annularHookPhase (u*(π/6)) : Real.Angle) := by
  obtain ⟨hw,hs⟩ := annular_cross_hook_argument hu
  have he : crossingHookArgument u 0 = u*(π/6) := by
    unfold crossingHookArgument
    rw [show 4*(0+u/8) = u/2 by ring,← hs,Real.arcsin_sin hw.1.le hw.2.le]
  rw [crossingHookSource,he]

theorem original_crossing_box_straight {b : Bool} {u δ x : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) (hx : x ∈ Icc (-δ) δ) :
    annularProjectedCore b (crossingStraightSource u x) = crossingBaseWrite u (x,0) ∧
    (annularSignedCore b (crossingStraightSource u x)).2.im = originalStraightDepth b u := by
  have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [h.positive],h.positive.le⟩
  have ha := h.angle (x,0) ⟨hx,hz⟩
  have hinv : (crossingStraighten u).symm (x,0) = annularStraightChart u (annularCrossPhase+x) := by
    change (x+crossingHookAbscissa (0+u/8),0+u/8) = (annularCrossPhase+x,u/8)
    simp only [zero_add,crossingHookAbscissa_center hu,add_comm x]
  rw [hinv] at ha
  change annularCrossPhase+x ∈ originalStraightRoom at ha
  exact ⟨by
    unfold crossingStraightSource crossingBaseWrite
    rw [hinv]
    exact original_annular_straight_chart b hu ha,
    original_straight_depth_all b hu ha⟩

theorem original_crossing_box_hook {b : Bool} {u δ y : ℝ}
    (h : OriginalCrossingRoom b u δ) (hy : y ∈ Icc (-δ) δ) :
    annularProjectedCore b (crossingHookSource u y) = crossingBaseWrite u (0,y) ∧
    (annularSignedCore b (crossingHookSource u y)).2.im = 0 := by
  have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [h.positive],h.positive.le⟩
  have hY := h.height (0,y) ⟨hz,hy⟩
  change y+u/8 ∈ Ioo (-(1/4):ℝ) (1/4) at hY
  have h₁ : -1 < 4*(y+u/8) := by linarith [hY.1]
  have h₂ : 4*(y+u/8) < 1 := by linarith [hY.2]
  have hw : crossingHookArgument u y ∈ originalHookRoom :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr h₁,Real.arcsin_lt_pi_div_two.mpr h₂⟩
  have hs : Real.sin (crossingHookArgument u y)/4 = y+u/8 := by
    unfold crossingHookArgument
    rw [Real.sin_arcsin h₁.le h₂.le]
    ring
  have hinv : (crossingStraighten u).symm (0,y) = annularHookChart (crossingHookArgument u y) := by
    change (0+crossingHookAbscissa (y+u/8),y+u/8) = _
    rw [zero_add,←hs,crossingHookAbscissa_sin hw]
    rfl
  exact ⟨by
    unfold crossingHookSource crossingBaseWrite
    rw [hinv,original_annular_hook_chart b hw],
    original_hook_depth_all b hw⟩

/-- Exact complete source fiber for every point of the closed corrected
square. The two possible reads are the two original branch parameters. -/
theorem original_crossing_box_source_fiber {b : Bool} {u δ : ℝ}
    (hu : u = 1 ∨ u = -1) (h : OriginalCrossingRoom b u δ) (q : ℝ × ℝ)
    (hq : q ∈ crossingClosedSquare δ) (s : Real.Angle) :
    annularProjectedCore b s = crossingBaseWrite u q ↔
      (q.2 = 0 ∧ s = crossingStraightSource u q.1) ∨
      (q.1 = 0 ∧ s = crossingHookSource u q.2) := by
  constructor
  · intro he
    have hclean : annularProjectedCore b s ∈ originalCleanCrossingBase b u := by
      rw [he]
      exact h.clean q hq
    have hcoords := congrArg (crossingRealRead u) he
    rw [crossingRealRead_write (h.angle q hq)] at hcoords
    rcases source_phase_of_cleanCrossingBase hclean with ⟨r,hr,hs⟩ | ⟨w,hw,hs⟩
    · rw [hs] at hcoords
      unfold crossingRealRead at hcoords
      rw [original_annular_straight_real_read b hu hr,crossingStraighten_straight hu] at hcoords
      have hx : r-annularCrossPhase = q.1 := congrArg Prod.fst hcoords
      have hrq : r = annularCrossPhase+q.1 := by linarith
      exact Or.inl ⟨(congrArg Prod.snd hcoords).symm,by rw [hs,crossingStraightSource,hrq]⟩
    · rw [hs] at hcoords
      unfold crossingRealRead at hcoords
      rw [original_annular_hook_real_read b hw,crossingStraighten_hook u hw] at hcoords
      have hy : Real.sin w/4-u/8 = q.2 := congrArg Prod.snd hcoords
      have heq : 4*(q.2+u/8) = Real.sin w := by linarith
      exact Or.inr ⟨(congrArg Prod.fst hcoords).symm,by
        rw [hs,crossingHookSource,crossingHookArgument,heq,Real.arcsin_sin hw.1.le hw.2.le]⟩
  · rcases q with ⟨x,y⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (original_crossing_box_straight hu h hq.1).1
    · exact (original_crossing_box_hook h hq.2).1

end Poincare4D.ActualDesignDatum
