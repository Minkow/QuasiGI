import Supplement.CentralCoordinates.String
import Supplement.QuadraticLabels.Degree

/-!
# Permutation degree from relations in the ambient group

All commutation checks involving the abelian group are reduced
to its chosen generators. No choice of field coordinates on its
whole image is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Block.Strings
open Fusion
variable {B : Block G} (D : B.Strings I F) [Finite I] [Finite F] [CharP F 2]
  {J : Type w} [Finite J] [Finite G] (P : Directions J F G)

theorem certificate (h : P.Independent) (n : 8 ≤ Nat.card J) (l : 2 ≤ Nat.card I)
    (e : D.L.val = P.line) (c : ∀ i t, ∀ z ∈ B.generators, Commute (P.x i t) z) :
    Amplification.Model G (Nat.card F ^ 9) := by
  apply D.frame.nine P h n l
  · exact fun a => DFunLike.congr_fun e a
  exact fun i t => generators_commute (c i t)

theorem degree (h : P.Independent) (n : 8 ≤ Nat.card J) (l : 2 ≤ Nat.card I)
    (e : D.L.val = P.line) (c : ∀ i t, ∀ z ∈ B.generators, Commute (P.x i t) z)
    {X : Type*} [Finite X] (ρ : G →* Equiv.Perm X) (i : Function.Injective ρ) :
    Nat.card F ^ 9 ≤ Nat.card X :=
  (D.certificate P h n l e c).degree ρ i

theorem power (h : P.Independent) (n : 8 ≤ Nat.card J) (l : 2 ≤ Nat.card I)
    (e : D.L.val = P.line) (c : ∀ i t, ∀ z ∈ B.generators, Commute (P.x i t) z)
    {a : ℕ} (s : a ≤ Nat.card F ^ 90) : Power G a :=
  D.frame.power P h n l (fun a => DFunLike.congr_fun e a)
    (fun i t => generators_commute (c i t)) s

end Block.Strings

end QIso.Supplement.CentralCoordinates
