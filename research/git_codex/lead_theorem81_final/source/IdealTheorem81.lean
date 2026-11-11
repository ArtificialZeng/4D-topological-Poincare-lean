import IdealTheorem81Conditional
import AnnularMajorant

namespace Poincare4D.IdealHandleModel

theorem idealTheorem81_holds : idealTheorem81Target :=
  idealTheorem81_of_annularMajorant annularMajorant_holds

end Poincare4D.IdealHandleModel
