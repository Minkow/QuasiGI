import Supplement.Unital.Double

/-!
# Eliminating central errors

Two endomorphisms identical modulo a central commutator subgroup
differ by a homomorphism into that subgroup. A common symmetry
acting trivially on the subgroup but with surjective difference
on the quotient forces this error to vanish.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement.Unital
open Subgroup MulAction Factors
universe u v w
variable {T : Type v} [Group T] {p : ℕ} {P Q : Sylow p T}

variable {G : Type u} [Group G] {L : Type w} [AddCommGroup L]

theorem rigid (q : G →* Multiplicative L) (c : q.ker ≤ center G)
    (m : ∀ z ∈ q.ker, ∃ x y : G, ⁅x,y⁆ = z)
    (s : G →* G) (fix : ∀ z ∈ q.ker, s z = z)
    (onto : ∀ g, ∃ x, q (s x * x⁻¹) = q g) (f h : G →* G)
    (r : ∀ g, f (s g) = s (f g)) (t : ∀ g, h (s g) = s (h g))
    (e : ∀ g, q (f g) = q (h g)) (g : G) : f g = h g := by
  have k (x : G) : f x * (h x)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  let δ : G →* G := {
    toFun x := f x * (h x)⁻¹
    map_one' := by rw [map_one,map_one,inv_one,mul_one]
    map_mul' := by
      intro x y
      have b := Subgroup.mem_center_iff.mp (c (k y)) (h x)⁻¹
      rw [map_mul,map_mul,mul_inv_rev,←mul_assoc (f x * f y),
        mul_assoc (f x) (f y),mul_assoc (f x) (h x)⁻¹,b,mul_assoc] }
  have vanish (z : G) (n : z ∈ q.ker) : δ z = 1 := by
    obtain ⟨x,y,rfl⟩ := m z n
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (c (k y)) (δ x)
  have inv (x : G) : δ (s x) = δ x := by
    change f (s x) * (h (s x))⁻¹ = _
    rw [r,t,←map_inv,←map_mul,fix _ (k x)]
    rfl
  obtain ⟨x,u⟩ := onto g
  have v : g * (s x * x⁻¹)⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,u,mul_inv_cancel]
  have z := vanish _ v
  rw [map_mul,map_inv,map_mul,map_inv,inv,mul_inv_cancel,inv_one,mul_one] at z
  exact mul_inv_eq_one.mp z

theorem pair_eq [Finite T] [IsSimpleGroup T] [Fact p.Prime] (d : Q ≠ P) (t : moves P Q)
    {a b : both P Q} (l : ∀ x ∈ P.toSubgroup, a.val x = b.val x) : a = b := by
  apply inv_mul_eq_one.mp
  apply determined d t
  intro x m
  change a.val⁻¹ (b.val x) = x
  rw [←l x m,MulAut.inv_apply_self]

end QIso.Supplement.Unital
