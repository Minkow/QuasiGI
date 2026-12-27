import Supplement.TableWeight.OuterPerm
import Supplement.TableWeight.Tables
import Supplement.TableWeight.LinearThreshold

/-!
# A single outer-group hypothesis for the table theorem

The nonabelian weight of each outer group suffices. In
particular, Schreier or the bound by the least index on the
entire outer order is enough. The proof with coefficient 112
is included for comparison.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Overlap Equiv Subgroup Finset Primitive
universe u
variable {G α : Type u} [Group G] [Finite G] [Fintype α]

theorem of_three [Nonempty α] (m : PrimitiveThree.{u}) (jp : PrimitiveLinear.{u} 40)
    (o : JointWeight.OuterMass.{u}) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 112 * Real.logb 2 (Fintype.card α) := by
  have b := mass (Costs.omega m.costs) (Costs.lambda m.costs) (numerical jp) o P ρ faithful acts
  rwa [show (8:ℝ)/3*42 = 112 by norm_num] at b

variable (o : JointWeight.OuterMass.{u})
include o

theorem bound [Nonempty α] (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 12 * Real.logb 2 (Fintype.card α) := by
  obtain ⟨p,w⟩ := bare_costs o
  have a := mass p w (fourth o) o P ρ faithful acts
  rwa [show (8:ℝ)/3*(9/2) = 12 by norm_num] at a

theorem latin [Nonempty α] (P : Table α) (τ : G →* Perm (Fin 3))
    (r b s : τ.ker →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ 24 * Real.logb 2 (Fintype.card α) := by
  obtain ⟨p,w⟩ := bare_costs o
  have a := paratopisms p w (fourth o) o P τ r b s faithful acts
  rwa [show (16:ℝ)/3*(9/2) = 24 by norm_num] at a

end QIso.Supplement.TableWeight
