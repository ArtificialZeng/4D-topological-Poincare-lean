import R11FConnectingModel
import R11FEndpoint

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
open Section10Skeleton

def north : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) 1,
  mem_sphere_zero_iff_norm.mpr (by simp)⟩
def south : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) (-1),
  mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem poles_distinct : north ≠ south := by
  intro h
  have he := congrArg (fun s : Sphere2 => s.val (0 : Fin 3)) h
  norm_num [north,south] at he

def rawPlus : C(Sphere2,State) :=
  ⟨initial 0 0,continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

def rawMinus : C(Sphere2,State) :=
  ⟨initial 3 (-3*rate),continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

def lowerDescender : C(Sphere2,State) :=
  ⟨fun s => initial ((1/2 : ℝ)*s.val 1) (s.val 2) s,
    continuous_const.prodMk ((continuous_const.mul
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val)).prodMk
        (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).prodMk continuous_id))⟩

theorem lowerDescender_embedding : IsClosedEmbedding lowerDescender :=
  lowerDescender.continuous.isClosedEmbedding (fun _ _ h => congrArg (fun x : State => x.2.2.2) h)

def obstacles : Set State := range lowerDescender

theorem obstacle_tag_le (x : State) (hx : x ∈ obstacles) : x.2.1 ≤ 1/2 := by
  rcases hx with ⟨s,rfl⟩
  have hd : |s.val (1 : Fin 3)| ≤ 1 :=
    (show |s.val (1 : Fin 3)| ≤ ‖s.val‖ from PiLp.norm_apply_le s.val 1).trans
      (mem_sphere_zero_iff_norm.mp s.property).le
  change (1/2 : ℝ)*s.val 1 ≤ 1/2
  linarith [le_abs_self (s.val (1 : Fin 3)), hd]

def beltAt (tag : ℝ) : C(Sphere2,State) :=
  ⟨fun s => (clock 1 half,tag,rate,s),continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

theorem beltAt_level (tag : ℝ) : range (beltAt tag) ⊆ commonLevel := by
  rintro _ ⟨s,rfl⟩
  change (clock 1 half).val + rate = 1
  unfold rate
  ring

theorem beltAt_embedding (tag : ℝ) : IsClosedEmbedding (beltAt tag) :=
  (beltAt tag).continuous.isClosedEmbedding (fun _ _ h => congrArg (fun x : State => x.2.2.2) h)

def ascender (a : Unit ⊕ (Unit ⊕ Unit)) : C(Sphere2,State) :=
  match a with
  | .inl _ => beltAt 3
  | .inr (.inl _) => beltAt 1
  | .inr (.inr _) => beltAt 2

def descender : Set State :=
  {p | p ∈ commonLevel ∧ p.2.2.2 = north ∧ 1/2 < p.2.1 ∧ p.2.1 < 3/2}

def modelTransverse (A D : Set State) (p : State) : Prop :=
  ∃ hp : p ∈ commonLevel, Nonempty (EndpointRead commonLevel
    ((Subtype.val : commonLevel → State) ⁻¹' D)
    ((Subtype.val : commonLevel → State) ⁻¹' A) ⟨p,hp⟩)

def world : BeltWorld State Sphere2 where
  BAction := Unit
  XAction _ := Unit
  H _ := Unit
  P _ := Unit
  M _ := Unit
  Row _ := Unit
  level _ := commonLevel
  flow := modelFlow
  height := height
  dir _ := 1
  endpoint _ _ := move 1
  rawA _ _ := rawPlus
  rawD _ _ := rawMinus
  obstacles _ := obstacles
  clearing := by
    intro _ _ _
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,he⟩ ⟨s,hs⟩
    have hx0 := obstacle_tag_le x hx
    have htag := congrArg (fun p : State => p.2.1) (he.trans hs.symm)
    change x.2.1-(1:ℝ) = 0 at htag
    linarith
  honestCarrier _ _ := range (beltAt 3)
  movedA _ _ a := range (ascender a)
  movedD _ _ _ := descender
  matching _ _ := Sum.inr (Sum.inl ())
  transverse _ := modelTransverse

theorem plusSource_model (i : ℕ) (s : Sphere2) :
    plusSource world () i () s = initial 1 0 s := by
  change (half,0+(1:ℝ),0,s) = (half,1,0,s)
  norm_num

theorem minusSource_model (i : ℕ) (s : Sphere2) :
    minusSource world () i () s = initial 2 (-3*rate) s := by
  change (half,3-(1:ℝ),-3*rate,s) = (half,2,-3*rate,s)
  norm_num

def movedTrace : C(unitInterval × Sphere2,State) :=
  ⟨fun p => modelMap p.1.val (initial 1 0 p.2),
    modelMap_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))))⟩

def modelBand (i : ℕ) : PlusExitBand world () i () where
  levelHeight := 1
  band :=
    { duration := ContinuousMap.const _ 1
      in_domain := fun _ _ => mem_univ _
      trace := movedTrace
      trace_eq := by
        intro t s
        change modelMap t.val (initial 1 0 s) =
          modelMap (t.val * 1) (plusSource world () i () s)
        rw [mul_one,plusSource_model]
      score := ⟨fun p => height (movedTrace p) - 1,
        (height_continuous.comp movedTrace.continuous).sub continuous_const⟩
      section_read := by
        intro t s h
        change height (movedTrace (t,s)) = 1
        exact sub_eq_zero.mp h
      bracket := by
        intro s
        right
        refine ⟨?_,?_,?_⟩
        · change (clock 0 half).val + (0+0*1^2*rate) - 1 ≤ 0
          rw [clock_zero]
          norm_num [half]
        · change 0 ≤ (clock (1:ℝ) half).val + (0+1*1^2*rate)-1
          unfold rate
          linarith
        · intro t u h
          change (clock t.val half).val + (0+t.val*1^2*rate)-1 <
            (clock u.val half).val + (0+u.val*1^2*rate)-1
          have hu : t.val < u.val := h
          have hc := clock_half_strict hu
          have hr := mul_lt_mul_of_pos_right hu rate_pos
          linarith }
  direction := fun _ => by change 0 < (1:ℝ)*1; norm_num
  score_read := fun _ _ => (one_mul _).symm

def windows : BeltWindowsR3 world () where
  honest _ _ := beltAt 3
  honest_range _ _ := rfl
  honest_level _ _ := beltAt_level 3
  minus _ _ := beltAt 2
  minus_flow i _ :=
    { time := ContinuousMap.const _ 1
      segment := fun _ _ => mem_univ _
      arrive := by
        intro s
        change beltAt 2 s = modelMap 1 (minusSource world () i () s)
        rw [minusSource_model]
        change (clock 1 half,2,rate,s) = (clock 1 half,2,-3*rate+1*2^2*rate,s)
        have hz : rate = -3*rate+1*2^2*rate := by ring
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext hz rfl)) }
  minus_level _ _ := beltAt_level 2
  plus_window i _ := modelBand i

theorem model_exitClock (i : ℕ) (s : Sphere2) :
    (modelBand i).band.exitClock (plusSource_clear world () i ()) s = 1 := by
  let B := (modelBand i).band
  let h := plusSource_clear world () i ()
  have h₀ := B.exit_score h s
  have h₁ : B.score (1,s) = 0 := by
    change (clock (1:ℝ) half).val + (0+1*1^2*rate)-1 = 0
    unfold rate
    linarith
  exact ((B.bracket s).resolve_left (h s)).2.2.injective (h₀.trans h₁.symm)

theorem model_belts_eq (i : ℕ) (a : world.Column i) :
    windows.belts.belt i a = ascender a := by
  rcases a with j | (c | c)
  · rfl
  · cases c
    apply ContinuousMap.ext
    intro s
    change movedTrace ((modelBand i).band.exitClock (plusSource_clear world () i ()) s,s) = beltAt 1 s
    rw [model_exitClock]
    change (clock 1 half,1,0+1*1^2*rate,s) = (clock 1 half,1,rate,s)
    simp
  · rfl

theorem descender_pair_plus : descender ∩ range (beltAt 1) = {beltAt 1 north} := by
  ext x
  constructor
  · rintro ⟨hd,s,rfl⟩
    have hs : s = north := hd.2.1
    exact mem_singleton_iff.mpr (congrArg (beltAt 1 ·) hs)
  · rintro hx
    obtain rfl := mem_singleton_iff.mp hx
    refine ⟨⟨beltAt_level 1 (mem_range_self north),rfl,?_,?_⟩,mem_range_self north⟩
    · change (1/2:ℝ) < 1
      norm_num
    · change (1:ℝ) < 3/2
      norm_num

theorem original_two_connector_hits :
    rawPlus north ∈ obstacles ∩ range rawPlus ∧ rawPlus south ∈ obstacles ∩ range rawPlus ∧
      rawPlus north ≠ rawPlus south := by
  have hn : rawPlus north ∈ obstacles := by
    refine ⟨north,?_⟩
    change initial ((1/2 : ℝ)*north.val 1) (north.val 2) north = initial 0 0 north
    simp [north]
  have hs : rawPlus south ∈ obstacles := by
    refine ⟨south,?_⟩
    change initial ((1/2 : ℝ)*south.val 1) (south.val 2) south = initial 0 0 south
    simp [south]
  refine ⟨⟨hn,mem_range_self north⟩,⟨hs,mem_range_self south⟩,?_⟩
  intro h
  exact poles_distinct (congrArg (fun x : State => x.2.2.2) h)

end Poincare4D.R11F.R3.Reference
