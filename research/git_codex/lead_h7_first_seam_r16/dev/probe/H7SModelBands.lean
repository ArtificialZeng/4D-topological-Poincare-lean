import H7SModelTransport

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.Model

open Section10Skeleton Section10H6
open Section10H6.Sanity (pt continuous_pt pt_eta emptyHomeo emptyMap)

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace Q] [T2Space P]

def bandMap (g : Q → P) (a b : unitInterval) (w : W (⊤ : Opens Q)) : W (⊤ : Opens P) :=
  pt P (g w.val.1) (affineTime a b w.val.2)

theorem bandEmbedding {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) : IsEmbedding (bandMap g a b) := by
  have h₁ : Continuous (fun w : W (⊤ : Opens Q) => g w.val.1) :=
    hg.comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun w : W (⊤ : Opens Q) => affineTime a b w.val.2) :=
    continuous_affineTime continuous_const continuous_const
      (continuous_snd.comp continuous_subtype_val)
  refine (((continuous_pt P).comp (h₁.prodMk h₂)).isClosedEmbedding ?_).isEmbedding
  intro x y h
  have hs : g x.val.1 = g y.val.1 := congrArg (fun w : W (⊤ : Opens P) => w.val.1) h
  have ht : affineTime a b x.val.2 = affineTime a b y.val.2 :=
    congrArg (fun w : W (⊤ : Opens P) => w.val.2) h
  have hab : (a : ℝ) < b := ab
  have htime : x.val.2 = y.val.2 := by
    apply Subtype.ext
    have he := congrArg Subtype.val ht
    change (1 - (x.val.2 : ℝ)) * (a : ℝ) + x.val.2 * b =
      (1 - (y.val.2 : ℝ)) * (a : ℝ) + y.val.2 * b at he
    rcases lt_trichotomy (x.val.2 : ℝ) (y.val.2 : ℝ) with hlt | heq | hgt
    · nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hlt)]
    · exact heq
    · nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hgt)]
  exact Subtype.ext (Prod.ext (ig hs) htime)

def band {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) : RelTriad (⊤ : Opens P) :=
  pushTriad (bandEmbedding hg ig ab) (Sanity.triad Q) rfl

def bandCert [T2Space Q] [ChartedSpace Euclidean4 Q] {g : Q → P}
    (hg : Continuous g) (ig : Function.Injective g) {a b : unitInterval} (ab : a < b) :
    TopCertificate (band hg ig ab) :=
  pushCertificate (bandEmbedding hg ig ab) (hs := rfl) (Sanity.certificate Q)

def bandProd {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) : TriadProduct (band hg ig ab) :=
  pushProduct (bandEmbedding hg ig ab) (hs := rfl) (Sanity.product Q)

theorem mem_band_carrier {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) (x : W (⊤ : Opens P)) :
    x ∈ (band hg ig ab).carrier ↔ x.val.1 ∈ range g ∧ a ≤ x.val.2 ∧ x.val.2 ≤ b := by
  change x ∈ bandMap g a b '' univ ↔ _
  constructor
  · rintro ⟨w, -, rfl⟩
    refine ⟨⟨w.val.1, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) ≤ (1 - (w.val.2 : ℝ)) * a + (w.val.2 : ℝ) * b
      have hab : (a : ℝ) ≤ b := le_of_lt ab
      nlinarith [mul_nonneg w.val.2.property.1 (sub_nonneg.mpr hab)]
    · change (1 - (w.val.2 : ℝ)) * a + (w.val.2 : ℝ) * b ≤ (b : ℝ)
      have hab : (a : ℝ) ≤ b := le_of_lt ab
      nlinarith [mul_nonneg (sub_nonneg.mpr w.val.2.property.2) (sub_nonneg.mpr hab)]
  · rintro ⟨⟨p, hp⟩, ha, hb⟩
    have hab : 0 < (b : ℝ) - a := sub_pos.mpr ab
    have ha' : (a : ℝ) ≤ x.val.2 := ha
    have hb' : (x.val.2 : ℝ) ≤ b := hb
    let t : unitInterval := ⟨((x.val.2 : ℝ) - a) / (b - a), div_nonneg (sub_nonneg.mpr ha') hab.le,
      (div_le_iff₀ hab).mpr (by linarith)⟩
    refine ⟨pt Q p t, trivial, Subtype.ext (Prod.ext hp ?_)⟩
    apply Subtype.ext
    change (1 - (t : ℝ)) * a + (t : ℝ) * b = x.val.2
    have ht : (t : ℝ) * ((b : ℝ) - a) = (x.val.2 : ℝ) - a := div_mul_cancel₀ _ hab.ne'
    linarith

theorem mem_band_lower {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) (x : W (⊤ : Opens P)) :
    x ∈ (band hg ig ab).lower ↔ x.val.1 ∈ range g ∧ x.val.2 = a := by
  change x ∈ bandMap g a b '' Sanity.lowerSet Q ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w.val.1, rfl⟩, by
      change affineTime a b w.val.2 = a
      rw [show w.val.2 = 0 from hw, affineTime_zero]⟩
  · rintro ⟨⟨p, hp⟩, ht⟩
    refine ⟨pt Q p 0, rfl, Subtype.ext (Prod.ext hp ?_)⟩
    change affineTime a b 0 = x.val.2
    rw [affineTime_zero, ht]

theorem mem_band_upper {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) (x : W (⊤ : Opens P)) :
    x ∈ (band hg ig ab).upper ↔ x.val.1 ∈ range g ∧ x.val.2 = b := by
  change x ∈ bandMap g a b '' Sanity.upperSet Q ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w.val.1, rfl⟩, by
      change affineTime a b w.val.2 = b
      rw [show w.val.2 = 1 from hw, affineTime_one]⟩
  · rintro ⟨⟨p, hp⟩, ht⟩
    refine ⟨pt Q p 1, rfl, Subtype.ext (Prod.ext hp ?_)⟩
    change affineTime a b 1 = x.val.2
    rw [affineTime_one, ht]

/-- An ambient-coordinate check for a marked product in a full cylinder. -/
def ReadsBand {Z : RelTriad (⊤ : Opens P)} (p : TriadProduct Z) (a b : unitInterval) : Prop :=
  ∀ x : Z.carrier, ((p.e x).1.val.val).1 = x.val.val.1 ∧
    affineTime a b (p.e x).2 = x.val.val.2

theorem bandProd_reads {g : Q → P} (hg : Continuous g) (ig : Function.Injective g)
    {a b : unitInterval} (ab : a < b) : ReadsBand (bandProd hg ig ab) a b := by
  intro x
  let hf := bandEmbedding hg ig ab
  let y := (hf.homeomorphImage (Sanity.triad Q).carrier).symm x
  have h := image_inv_val hf (Sanity.triad Q).carrier x
  change bandMap g a b y.val = x.val at h
  have hb := congrArg (fun w : W (⊤ : Opens P) => w.val.1) h
  have ht := congrArg (fun w : W (⊤ : Opens P) => w.val.2) h
  exact ⟨hb, ht⟩

omit [T2Space P] in
theorem flipProd_reads {Z : RelTriad (⊤ : Opens P)} {p : TriadProduct Z}
    {a b : unitInterval} (h : ReadsBand p a b) : ReadsBand (flipProduct p) b a := by
  intro x
  let q := p.e.symm ((p.e x).1, 1)
  have hq := (h q).1
  change ((p.e (p.e.symm ((p.e x).1, 1))).1.val.val).1 = q.val.val.1 at hq
  rw [p.e.apply_symm_apply] at hq
  constructor
  · exact hq.symm.trans (h x).1
  · refine (?_ : affineTime b a (unitInterval.symm (p.e x).2) =
        affineTime a b (p.e x).2).trans (h x).2
    apply Subtype.ext
    simp [affineTime, unitInterval.symm]
    ring

end Poincare4D.H7S.Model
