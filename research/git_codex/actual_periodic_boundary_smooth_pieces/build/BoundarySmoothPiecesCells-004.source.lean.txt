import BoundarySmoothPiecesTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPeriodicBoundarySmoothPieces
open Set Topology
open scoped ContDiff
open GlobalSelfPlumbing

def AffineLaw (f : Coordinates → ℝ) : Prop :=
  ∀ x y : Coordinates, ∀ a b : ℝ, a + b = 1 →
    f (a • x + b • y) = a * f x + b * f y

theorem law_const (c : ℝ) : AffineLaw (fun _ => c) := by
  intro x y a b hab
  rw [← add_mul, hab, one_mul]

theorem law_fst : AffineLaw (fun p => p.1) := by intro x y a b hab; rfl
theorem law_snd_fst : AffineLaw (fun p => p.2.1) := by intro x y a b hab; rfl

theorem AffineLaw.add {f g : Coordinates → ℝ} (hf : AffineLaw f) (hg : AffineLaw g) :
    AffineLaw (fun p => f p + g p) := by
  intro x y a b hab
  dsimp only
  rw [hf x y a b hab, hg x y a b hab]
  ring

theorem AffineLaw.sub {f g : Coordinates → ℝ} (hf : AffineLaw f) (hg : AffineLaw g) :
    AffineLaw (fun p => f p - g p) := by
  intro x y a b hab
  dsimp only
  rw [hf x y a b hab, hg x y a b hab]
  ring

theorem AffineLaw.div_const {f : Coordinates → ℝ} (hf : AffineLaw f) (c : ℝ) :
    AffineLaw (fun p => f p / c) := by
  intro x y a b hab
  dsimp only
  rw [hf x y a b hab]
  ring

def graphArgument (p : Coordinates) : ℝ := p.1 + p.2.1/2

def sigmaBranch (negative : Bool) (i : Fin 3) (p : Coordinates) : ℝ :=
  if negative then
    if i = 0 then Real.pi/2-p.1 else if i = 1 then p.2.1/2 else 3*Real.pi/2-p.1
  else -p.1

def thetaBranch (negative : Bool) (i : Fin 3) (p : Coordinates) : ℝ :=
  if negative then
    if i = 0 then Real.pi/2+p.2.1/2 else if i = 1 then p.1+p.2.1 else 3*Real.pi/2+p.2.1/2
  else Real.pi/2+p.2.1/2

def rawWeight (negative : Bool) (i : Fin 3) (p : Coordinates) : ℝ :=
  (BoundaryPeriodicLocal.gap/2-sigmaBranch negative i p)/BoundaryPeriodicLocal.gap

def scalarCell (lo hi : ℝ) (i : Fin 3) : Set ℝ :=
  if i = 0 then Iic lo else if i = 1 then Icc lo hi else Ici hi

def cell (negative : Bool) (k : Piece) : Set Coordinates :=
  (graphArgument ⁻¹' scalarCell (Real.pi/2) (3*Real.pi/2) k.1) ∩
  (rawWeight negative k.1 ⁻¹' scalarCell 0 1 k.2.1) ∩
  (sigmaBranch negative k.1 ⁻¹' (if k.2.2 then Ici 0 else Iic 0))

theorem law_graphArgument : AffineLaw graphArgument := law_fst.add (law_snd_fst.div_const 2)

theorem law_sigmaBranch (negative : Bool) (i : Fin 3) : AffineLaw (sigmaBranch negative i) := by
  change AffineLaw (fun p => sigmaBranch negative i p)
  cases negative
  · simpa [sigmaBranch] using (law_const 0).sub law_fst
  · fin_cases i
    · simpa [sigmaBranch] using (law_const (Real.pi/2)).sub law_fst
    · simpa [sigmaBranch] using law_snd_fst.div_const 2
    · simpa [sigmaBranch] using (law_const (3*Real.pi/2)).sub law_fst

theorem law_rawWeight (negative : Bool) (i : Fin 3) : AffineLaw (rawWeight negative i) :=
  ((law_const (BoundaryPeriodicLocal.gap/2)).sub (law_sigmaBranch negative i)).div_const _

theorem contDiff_graphArgument : ContDiff ℝ ∞ graphArgument := by unfold graphArgument; fun_prop

theorem contDiff_sigmaBranch (negative : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (sigmaBranch negative i) := by
  change ContDiff ℝ ∞ (fun p => sigmaBranch negative i p)
  cases negative <;> fin_cases i <;> simp [sigmaBranch] <;> fun_prop

theorem contDiff_thetaBranch (negative : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (thetaBranch negative i) := by
  change ContDiff ℝ ∞ (fun p => thetaBranch negative i p)
  cases negative <;> fin_cases i <;> simp [thetaBranch] <;> fun_prop

theorem contDiff_rawWeight (negative : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (rawWeight negative i) :=
  (contDiff_const.sub (contDiff_sigmaBranch negative i)).div_const _

theorem convex_le {f : Coordinates → ℝ} (hf : AffineLaw f) (r : ℝ) :
    Convex ℝ {p | f p ≤ r} := by
  intro x hx y hy a b ha hb hab
  change f (a • x + b • y) ≤ r
  rw [hf x y a b hab]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  calc
    a * f x + b * f y ≤ a*r+b*r := add_le_add h1 h2
    _ = (a+b)*r := by ring
    _ = r := by rw [hab, one_mul]

theorem convex_ge {f : Coordinates → ℝ} (hf : AffineLaw f) (r : ℝ) :
    Convex ℝ {p | r ≤ f p} := by
  intro x hx y hy a b ha hb hab
  change r ≤ f (a • x + b • y)
  rw [hf x y a b hab]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  calc
    r = (a+b)*r := by rw [hab, one_mul]
    _ = a*r+b*r := by ring
    _ ≤ a*f x+b*f y := add_le_add h1 h2

theorem convex_scalarCell {f : Coordinates → ℝ} (hf : AffineLaw f) (lo hi : ℝ) (i : Fin 3) :
    Convex ℝ (f ⁻¹' scalarCell lo hi i) := by
  fin_cases i
  · convert convex_le hf lo using 1
    ext p
    simp [scalarCell]
  · convert (convex_ge hf lo).inter (convex_le hf hi) using 1
    ext p
    simp [scalarCell]
  · convert convex_ge hf hi using 1
    ext p
    simp [scalarCell]

theorem closed_scalarCell {f : Coordinates → ℝ} (hf : Continuous f) (lo hi : ℝ) (i : Fin 3) :
    IsClosed (f ⁻¹' scalarCell lo hi i) := by
  fin_cases i
  · simpa [scalarCell] using isClosed_Iic.preimage hf
  · simpa [scalarCell] using isClosed_Icc.preimage hf
  · simpa [scalarCell] using isClosed_Ici.preimage hf

theorem cell_closed (negative : Bool) (k : Piece) : IsClosed (cell negative k) := by
  refine ((closed_scalarCell contDiff_graphArgument.continuous _ _ _).inter
    (closed_scalarCell (contDiff_rawWeight negative k.1).continuous _ _ _)).inter ?_
  cases k.2.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact isClosed_Iic.preimage (contDiff_sigmaBranch negative k.1).continuous
  · exact isClosed_Ici.preimage (contDiff_sigmaBranch negative k.1).continuous

theorem cell_convex (negative : Bool) (k : Piece) : Convex ℝ (cell negative k) := by
  refine ((convex_scalarCell law_graphArgument _ _ _).inter
    (convex_scalarCell (law_rawWeight negative k.1) _ _ _)).inter ?_
  cases k.2.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact convex_le (law_sigmaBranch negative k.1) 0
  · exact convex_ge (law_sigmaBranch negative k.1) 0

theorem exists_scalarCell (lo hi t : ℝ) : ∃ i : Fin 3, t ∈ scalarCell lo hi i := by
  by_cases hl : t ≤ lo
  · exact ⟨0,by simpa [scalarCell] using hl⟩
  · by_cases hh : t ≤ hi
    · exact ⟨1,by simpa [scalarCell] using And.intro (le_of_not_ge hl) hh⟩
    · exact ⟨2,by simpa [scalarCell] using le_of_not_ge hh⟩

theorem cells_cover (negative : Bool) : (⋃ k : Piece, cell negative k) = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨i,hi⟩ := exists_scalarCell (Real.pi/2) (3*Real.pi/2) (graphArgument p)
  obtain ⟨j,hj⟩ := exists_scalarCell 0 1 (rawWeight negative i p)
  by_cases hs : 0 ≤ sigmaBranch negative i p
  · exact mem_iUnion.mpr ⟨(i,j,true),⟨⟨hi,hj⟩,hs⟩⟩
  · exact mem_iUnion.mpr ⟨(i,j,false),⟨⟨hi,hj⟩,le_of_not_ge hs⟩⟩

end Poincare4D.ActualPeriodicBoundarySmoothPieces
