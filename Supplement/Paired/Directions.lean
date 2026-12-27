import Supplement.Fusion.Line

/-!
# Central commutators with prescribed coefficients

The maps indexed by I need not be homomorphisms. The assumptions give
only a central additive parameter and a linear dependence on the first
field variable in each commutator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup Multiplicative
universe v u
variable {G F : Type v} [Group G] [Field F] {I : Type u}

structure Directions (I : Type u) (F G : Type v) [Field F] [Group G] where
  line : Multiplicative F →* G
  inj : Function.Injective line
  x : I → F → G
  column : I → F → I → F
  central : ∀ i t a, Commute (x i t) (line a)
  bracket : ∀ i j t s, ⁅x i t,x j s⁆ = line (ofAdd (t * column j s i))

namespace Directions
variable (P : Directions I F G)

def z (a : F) : G := P.line (ofAdd a)

theorem faithful : Function.Injective P.z :=
  P.inj.comp ofAdd.injective

theorem zero : P.z 0 = 1 := map_one P.line
theorem add (a b : F) : P.z (a+b) = P.z a * P.z b := map_mul P.line _ _
theorem neg (a : F) : P.z (-a) = (P.z a)⁻¹ := map_inv P.line _

def generators : Set G := Set.range P.z ∪ {x | ∃ i t, x = P.x i t}
abbrev group := closure P.generators

theorem z_mem (a : F) : P.z a ∈ P.group :=
  subset_closure (Or.inl ⟨a,rfl⟩)

theorem x_mem (i : I) (t : F) : P.x i t ∈ P.group :=
  subset_closure (Or.inr ⟨i,t,rfl⟩)

theorem commutes {g : G} (m : g ∈ P.group) (a : F) : Commute g (P.z a) := by
  induction m using closure_induction with
  | mem g h =>
    rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
    · exact (Commute.all _ _).map P.line
    exact P.central _ _ _
  | one => exact Commute.one_left _
  | mul _ _ _ _ h k => exact h.mul_left k
  | inv _ _ h => exact h.inv_left

theorem mul_right {x g h : G} {a b : F} (m : g ∈ P.group)
    (p : ⁅x,g⁆ = P.z a) (q : ⁅x,h⁆ = P.z b) : ⁅x,g*h⁆ = P.z (a+b) := by
  have t : ⁅x,g*h⁆ = ⁅x,g⁆ * (g*⁅x,h⁆*g⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [t,p,q,(P.commutes m b).mul_inv_cancel,P.add]

theorem inv_right {x g : G} {a : F} (m : g ∈ P.group)
    (p : ⁅x,g⁆ = P.z a) : ⁅x,g⁻¹⁆ = P.z (-a) := by
  have t : ⁅x,g⁻¹⁆ = g⁻¹ * (⁅x,g⁆)⁻¹ * g := by
    simp only [commutatorElement_def]
    group
  rw [t,p,←P.neg,(P.commutes m (-a)).inv_mul_cancel]

end Directions

end QIso.Supplement.Fusion
