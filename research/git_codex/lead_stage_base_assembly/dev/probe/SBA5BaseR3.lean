import SBA5ResidualR2Certified
import SBA5ResidualR2Transport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.SBA5
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open SmoothStageLead
namespace BaseR3

def certifiedFamily (T : LevelTree) (hA1 : SBase.A1) (d : ℕ) (v : Vertex T d) :
    R2.CertifiedRawAtlas (T.sign d v) := R2.certifiedOfA1 hA1 (T.sign d v)

def rawFamily (T : LevelTree) (hA1 : SBase.A1) (d : ℕ) (v : Vertex T d) : RawAtlas (T.sign d v) :=
  (certifiedFamily T hA1 d v).raw

theorem rawFamily_literal (T : LevelTree) (hA1 : SBase.A1) (d : ℕ) (v : Vertex T d)
    (i : (rawFamily T hA1 d v).I) :
    R2.A1Shape (T.sign d v) ((rawFamily T hA1 d v).chart i) ∨
      ∃ b, (rawFamily T hA1 d v).chart i = (SBase.blockPatch (T.sign d v) b).half :=
  (certifiedFamily T hA1 d v).literal i
end BaseR3

def baseOfA1Certified (T : LevelTree) (m : ℕ) (hA1 : SBase.A1) : StageBase T m :=
  BaseR2.baseOfRaw T m (BaseR3.rawFamily T hA1)

theorem baseOfA1Certified_nonempty (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) :
    Nonempty (StageBase T m) := ⟨baseOfA1Certified T m hA1⟩

theorem raw_transition_to_certified_base (hA1 : SBase.A1) (T : LevelTree) (m d : ℕ)
    (hd : d ≤ m) (v : Vertex T d) (e : SBase.Chart (T.sign d v))
    (hU : Nonempty (BaseR2.offBlock T m d hd v))
    (hc : ∀ j, Compat e ((BaseR3.rawFamily T hA1 d v).chart j))
    (j : (baseOfA1Certified T m hA1).ι) :
    Compat (transport (BaseR2.offBlock T m d hd v) hU (SSLeafCarrier.offSeamMap T m d hd v)
      (SSLeafCarrier.isOpenEmbedding_offSeamMap T m d hd v) e) ((baseOfA1Certified T m hA1).chart j) :=
  R2.raw_transition_to_base T m (BaseR3.rawFamily T hA1) d hd v e hU hc j
end Poincare4D.SBA5
