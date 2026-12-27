import Quasigroup.RebuiltConclusion
import Supplement.SimpleOrders.Weight

/-!
# The search with one finite-group hypothesis

The ordinary package retains the original four-field interface.
Only the isolated build imports this module.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
universe u

structure Inputs : Prop where
  orders : SimpleOrders.Residual.{u}

namespace Inputs

theorem laws (h : Inputs.{u}) : KnownBoard.Laws.{u} 40 :=
  ⟨h.orders.representations, h.orders.local_bound.price, h.orders.local_bound.simple,
    h.orders.automorphisms, h.orders.choices⟩

theorem concrete (h : Inputs.{0}) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n 40 Rebuilt.saving,
      ∀ P Q : Table (Fin n), Rebuilt.Specification h.laws w P Q :=
  Rebuilt.concrete h.laws

end Inputs
end QIso.Supplement
