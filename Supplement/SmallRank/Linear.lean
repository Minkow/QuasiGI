import Supplement.SmallRank.Ready
import Supplement.SmallRank.Difference
import Supplement.LinearPair.Generators

/-!
# Paying two generators for a linear subgroup

All subsequent witnesses are counted separately from the two
generators of the linear block. The argument does not assume
that the derived group itself is simple or perfect.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

variable [Finite V] [Finite K] [IsSimpleGroup T]

theorem with_linear (C : Chart O n) (d : 2 ≤ n) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) (L : List (Recognition.Derived O))
    (u : ∀ H : Subgroup (V ≃ₗ[K] V), H ≤ Recognition.Derived O → ContainsLinear C H →
      (∀ g ∈ L, g.val ∈ H) → Ready H O) : Generated T (L.length + 2) := by
  obtain ⟨a,b,p⟩ := SL.pair (K := K) (N := Fin n)
  let f := LowPolar.block C (by omega : 3 < Nat.card K)
  have h : Room O := Or.inl (by have := C.rank; omega)
  apply generates h e (f a :: f b :: L)
  intro H k m
  apply u H k _ (fun g i => m g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ i)))
  have r : Subgroup.closure {a,b} ≤ H.comap (linear C) := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|rfl)
    · exact m (f _) List.mem_cons_self
    exact m (f _) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [p] at r
  exact fun x => r (Subgroup.mem_top x)

omit [Finite V] [Finite K] in
theorem Generated.test [Finite T] {k m : ℕ} (g : Generated T k) (h : k ≤ m)
    (p : ∃ t : T, Nat.card T ^ m ≤ Threshold.height t ^ 40) : Threshold.Test T := by
  obtain ⟨t,s⟩ := p
  exact ⟨t,g.bound.trans ((Nat.pow_le_pow_right Nat.card_pos h).trans s)⟩

end QIso.Supplement.SmallRank
