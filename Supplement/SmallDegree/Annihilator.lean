import Supplement.SmallDegree.Projection
import Supplement.FullDegree.Binary
import Supplement.SmallDegree.Prime

/-!
# Annihilators over prime fields

A subgroup projects to a subspace over the prime field. Its
annihilator has at least the subgroup index divided by the width,
even when the scalar subgroup acts on the points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V]

theorem binary_prime {a : ℕ} (e : a = 2) : a.Prime := by rw [e]; decide

variable (q : (Nat.card K).Prime) (A : Subgroup (group P))

def image (q : (Nat.card K).Prime) (A : Subgroup (group P)) : Submodule K R where
  carrier := {z | ∃ g : A, param P g.val = z}
  zero_mem' := ⟨1,param_zero P⟩
  add_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g*h,param_add P _ _⟩
  smul_mem' := by
    rintro c _ ⟨g,rfl⟩
    obtain ⟨n,rfl⟩ := prime_cast q c
    refine ⟨g^n,?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    change param P (g.val^n) = n • param P g.val
    induction n with
    | zero => rw [pow_zero,param_zero,zero_smul]
    | succ n ih => rw [pow_succ,param_add,ih,succ_nsmul]

def annihilator (q : (Nat.card K).Prime) (A : Subgroup (group P)) : Submodule K R :=
  perp P.residual.B (image P q A)

theorem index_bound [Finite K] :
    A.index ≤ Nat.card (annihilator P q A) * width O := by
  letI := Implementer.finiteLinear K V
  let Y := image P q A
  let L := annihilator P q A
  have u : Nat.card Y ≤ Nat.card A := by
    apply Nat.card_le_card_of_surjective (fun g : A => (⟨param P g.val,g,rfl⟩ : Y))
    rintro ⟨z,g,rfl⟩
    exact ⟨g,rfl⟩
  have b : Nat.card R = Nat.card Y * Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := R),
      Module.natCard_eq_pow_finrank (K := K) (V := Y),
      Module.natCard_eq_pow_finrank (K := K) (V := L),←pow_add]
    have c := codimension P.residual.B Y
    change _ = Nat.card K ^ (finrank K Y + finrank K (perp P.residual.B Y))
    congr 1
    omega
  have l := size P
  rw [b,mul_assoc] at l
  letI : Nonempty A := ⟨⟨1,A.one_mem⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := A))
  rw [A.index_mul_card,mul_comm]
  exact l.trans (Nat.mul_le_mul_right _ u)

theorem orthogonal (z : annihilator P q A) {g : group P} (h : g ∈ A) :
    O.B z.val.val (param P g).val = 0 := z.property _ ⟨⟨g,h⟩,rfl⟩

end QIso.Supplement.SmallDegree
