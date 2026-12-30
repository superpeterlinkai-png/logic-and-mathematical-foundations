import FrontOutput
import RetainCopy
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Agency Tableau

def isStit {A : Type} : Formula A → Bool
  | .modal (.stit _) _ => true
  | _ => false

end Foundations.Machine.SourceCols
