import EndInitialComparison

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open EndLocalRounding

variable {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)

def lowerCone : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ morseNormalForm hk c z.1+z.2≤c-ε}

/-- The combined positive-radius/time cap, before rounding. Its attaching
face is exactly the original lower level. It is not identified with the
literal original rectangular half-handle. -/
def halfEllipsoid : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ ‖posPart hk z.1‖^2+2*z.2≤r^2 ∧
    ‖negPart hk z.1‖^2≤2*ε+‖posPart hk z.1‖^2+2*z.2}

theorem lower_union_halfEllipsoid :
    lowerCone hk c ε ∪ halfEllipsoid hk ε r = sharpCone hk ε r := by
  ext z
  simp only [mem_union, lowerCone, halfEllipsoid, sharpCone, mem_ofPred_eq,
    morseNormalForm_split, modelSharpUnionBound]
  rw [le_max_iff]
  constructor
  · rintro (⟨ht,hl⟩|⟨ht,hb,ha⟩)
    · exact ⟨ht,Or.inr (by linarith)⟩
    · exact ⟨ht,Or.inl hb⟩
  · rintro ⟨ht,hb|ha⟩
    · by_cases hl : c+(1/2:ℝ)*(‖posPart hk z.1‖^2-‖negPart hk z.1‖^2)+z.2≤c-ε
      · exact Or.inl ⟨ht,hl⟩
      · exact Or.inr ⟨ht,hb,by linarith⟩
    · exact Or.inl ⟨ht,by linarith⟩

theorem capRatio_le_one (hδ : 0<δ) (hδr : δ<r^2) (y : MorseModel n) :
    capRatio hk ε r δ y≤1 := by
  have hB : 0<modelSharpUnionBound ε r (‖negPart hk y‖^2) :=
    modelSharpUnionBound_pos (hr := by intro hr; rw [hr] at hδr; nlinarith)
  exact (div_le_one hB).mpr smoothCap_le_max_sub

theorem capRatio_one_of_large (hδ : 0<δ) {y : MorseModel n}
    (hy : r^2+2*ε+δ≤‖negPart hk y‖^2) : capRatio hk ε r δ y=1 := by
  have hpos : 0<‖negPart hk y‖^2-2*ε := by nlinarith [sq_nonneg r]
  simp only [capRatio,smoothCap_upper hδ hy,modelSharpUnionBound,
    max_eq_right (show r^2≤‖negPart hk y‖^2-2*ε by linarith),div_self (ne_of_gt hpos)]

theorem coneRound_eq_self_of_large (hδ : 0<δ) {z : MorseModel n × ℝ}
    (hz : r^2+2*ε+δ≤‖negPart hk z.1‖^2) : coneRound hk ε r δ z=z := by
  apply Prod.ext
  · exact modelSharpUnionRound_eq_self_of_negPart_large hk ε r δ hδ hz
  · change capRatio hk ε r δ z.1*z.2=z.2
    rw [capRatio_one_of_large hk ε r δ hδ hz,one_mul]

/-- Actual physical lower values, including time, control deep fixedness. -/
theorem coneRound_deep_fixed (hδ : 0<δ) (η : ℝ) (hη : r^2+δ≤2*η)
    (z : MorseModel n × ℝ) (ht : 0≤z.2)
    (hz : morseNormalForm hk c z.1+z.2≤c-ε-η) :
    coneRound hk ε r δ z=z := by
  apply coneRound_eq_self_of_large hk ε r δ hδ
  rw [morseNormalForm_split] at hz
  nlinarith [sq_nonneg ‖posPart hk z.1‖]

theorem coneRound_time_le (hδ : 0<δ) (hδr : δ<r^2)
    (z : MorseModel n × ℝ) (ht : 0≤z.2) : (coneRound hk ε r δ z).2≤z.2 := by
  exact mul_le_of_le_one_left ht (capRatio_le_one hk ε r δ hδ hδr z.1)

theorem coneRound_ceiling_iff (hδ : 0<δ) (hδr : δ<r^2)
    (h : ℝ) (hh : r^2+δ≤2*h) (z : MorseModel n × ℝ)
    (hz : z∈sharpCone hk ε r) :
    (coneRound hk ε r δ z).2≤h ↔ z.2≤h := by
  by_cases ha : r^2+2*ε+δ≤‖negPart hk z.1‖^2
  · rw [coneRound_eq_self_of_large hk ε r δ hδ ha]
  · have ha' : ‖negPart hk z.1‖^2<r^2+2*ε+δ := lt_of_not_ge ha
    have ht : z.2≤h := by
      have hbound : modelSharpUnionBound ε r (‖negPart hk z.1‖^2)≤r^2+δ := by
        apply max_le
        · linarith
        · linarith
      have hz' := hz.2.trans hbound
      nlinarith [sq_nonneg ‖posPart hk z.1‖]
    exact ⟨fun _ => ht, fun _ => (coneRound_time_le hk ε r δ hδ hδr z hz.1).trans ht⟩

variable (R₀ R₁ h : ℝ)

def sharpSlab : Set (MorseModel n × ℝ) :=
  {z | z∈sharpCone hk ε r ∧ z.2≤h}

def initialSlab : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ z.2≤h ∧ endFamily hk c ε r δ R₀ R₁ 0 z≤0}

theorem coneRound_initialSlab_iff (hε : 0≤ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hh : r^2+δ≤2*h) (z : MorseModel n × ℝ) :
    coneRound hk ε r δ z∈initialSlab hk c ε r δ R₀ R₁ h ↔
      z∈sharpSlab hk ε r h := by
  have hm := coneRound_initial_iff hk c ε r δ R₀ R₁ hε hδ hδr hR hR₀ hbig z
  constructor
  · intro hz
    have hz' := hm.mp ⟨hz.1,hz.2.2⟩
    exact ⟨hz',(coneRound_ceiling_iff hk ε r δ hδ hδr h hh z hz').mp hz.2.1⟩
  · intro hz
    have hz' := hm.mpr hz.1
    exact ⟨hz'.1,(coneRound_ceiling_iff hk ε r δ hδ hδr h hh z hz.1).mpr hz.2,hz'.2⟩

/-- Relative halfspace and physical-ceiling comparison with an explicit
producer; its inverse is the reciprocal radial formula, not an existence
assumption. -/
def initialSlabHomeomorph (hε : 0≤ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hh : r^2+δ≤2*h) :
    (sharpSlab hk ε r h) ≃ₜ (initialSlab hk c ε r δ R₀ R₁ h) :=
  (coneRoundingHomeomorph hk ε r δ hδ hδr).subtype fun z =>
    (coneRound_initialSlab_iff hk c ε r δ R₀ R₁ h hε hδ hδr hR hR₀ hbig hh z).symm

end Poincare4D.EndRoundingSameCut
