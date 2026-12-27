import Supplement.WittAction.Action

/-!
# Fixed points in regular prime orbits

If a normalizing element centralizes no nontrivial element of a
prime group, two fixed points off the common fixed set cannot be
in the same prime orbit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {p : ℕ} [Fact p.Prime] {H : Subgroup G} {a : G}

theorem cycle_unique (c : Nat.card H = p) (n : a ∈ H.normalizer)
    (e : ∀ g ∈ H, Commute a g → g = 1) {x : X}
    (m : x ∉ Fix H X) (k : a • x = x) {g : G} (u : g ∈ H)
    (l : a • (g • x) = g • x) : g = 1 := by
  have d := orbit_order H x
  rw [free_orbit c m,c] at d
  have b : stabilizer H x = ⊥ := Subgroup.card_eq_one.mp
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (d.trans (mul_one p).symm))
  have t : g⁻¹ * (a*g*a⁻¹) ∈ H :=
    H.mul_mem (H.inv_mem u) ((mem_normalizer_iff.mp n g).mp u)
  have q : (⟨_,t⟩ : H) ∈ stabilizer H x := by
    rw [mem_stabilizer_iff]
    change (g⁻¹ * (a*g*a⁻¹)) • x = x
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr k.symm,mul_smul,l,inv_smul_smul]
  have i : g⁻¹ * (a*g*a⁻¹) = 1 := congrArg Subtype.val (mem_bot.mp (b.le q))
  exact e g u (mul_inv_eq_iff_eq_mul.mp (inv_mul_eq_one.mp i).symm)

theorem fixed_bound (X : Type u) [MulAction G X] [Finite X] (c : Nat.card H = p)
    (n : a ∈ H.normalizer) (e : ∀ g ∈ H, Commute a g → g = 1) :
    (Function.fixedPoints (toPermHom G X a) \ Fix H X).ncard * p ≤ Nat.card X := by
  let Y := Function.fixedPoints (toPermHom G X a) \ Fix H X
  let f (t : Y × H) : X := t.2.val • t.1.val
  have j : Function.Injective f := by
    rintro ⟨x,g⟩ ⟨y,h⟩ (w : g.val • x.val = h.val • y.val)
    have v : (g.val⁻¹*h.val) • y.val = x.val := by rw [mul_smul,←w,inv_smul_smul]
    have r := cycle_unique c n e y.property.2 y.property.1
      (H.mul_mem (H.inv_mem g.property) h.property) (by rw [v]; exact x.property.1)
    rw [r,one_smul] at v
    exact Prod.ext (Subtype.ext v.symm) (Subtype.ext (inv_mul_eq_one.mp r))
  have l := Nat.card_le_card_of_injective _ j
  rw [Nat.card_prod,c,Nat.card_coe_set_eq] at l
  exact l

end QIso.Supplement.Witt
