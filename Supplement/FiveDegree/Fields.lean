import Supplement.Index.MatrixOrder

/-!
# Counting field twists by the extension degree

Each field map is an algebra homomorphism over the prime field.
Count these maps by the extension degree before multiplying by
the bound for the linear representatives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open Index

variable [Finite K] [Finite V]

omit [Finite V] in
theorem room_two (p r : ℕ) (a : 2 ≤ p) (e : p^r = 4 ∨ p^r = 9) : r ≤ 2 := by
  by_contra! h
  have b : p = 2 := by
    by_contra n
    have k : 3^3 ≤ p^r := (Nat.pow_le_pow_left (by omega : 3 ≤ p) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  subst p
  by_cases d : r = 3
  · subst r; omega
  have k : 2^4 ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem field_bound (O : Model K V) {b : ℕ}
    (k : ∀ p n : ℕ, 2 ≤ p → p^n = Nat.card K → n ≤ b) :
    Nat.card (Faces.semi O) ≤ b * Nat.card (Index.Matrices (Recognition.Derived O)) := by
  letI := Implementer.finiteLinear K V
  let p := ringChar K
  have h : p.Prime := CharP.char_is_prime K _
  letI : Fact p.Prime := ⟨h⟩
  letI := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
  rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at e
  have c := (card_algHom_le_finrank (ZMod p) K K).trans (k p _ h.two_le e.symm)
  let j (σ : K ≃+* K) := (Hermitian.asAlg p σ).toAlgHom
  have i : Function.Injective j := fun _ _ b => RingEquiv.ext (fun x => DFunLike.congr_fun b x)
  have u := field_labels (Recognition.Derived O) j i
  exact u.trans (Nat.mul_le_mul_right _ c)

theorem quadratic_field (q : Nat.card K = 4 ∨ Nat.card K = 9)
    (O : Model K V) (hi : 5 ≤ finrank K V) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 3 * (2 * Nat.card (fullGroup O)) := by
  letI := Implementer.finiteLinear K V
  have u := field_bound O (b := 2) (fun p n h e => room_two p n h (by rw [e]; exact q))
  exact (Faces.semi O).index_mul_card.ge.trans
    (Nat.mul_le_mul (Faces.index hi O) (u.trans (Nat.mul_le_mul_left _ (similitudes O (.inl hi)))))

omit [Finite V] in
theorem odd_size (n : (2 : K) ≠ 0) (b : ¬ (Nat.card K).Prime) :
    Nat.card K = 9 ∨ 16 ≤ Nat.card K := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hp,e,z,r⟩ := FiniteField.card' K
  have s : 3 ≤ p := by
    have g := z.two_le
    by_contra! h
    have t := CharP.cast_eq_zero K p
    rw [show p = 2 by omega,Nat.cast_ofNat] at t
    exact n t
  rw [Nat.card_eq_fintype_card,r] at b ⊢
  have a : 2 ≤ (e:ℕ) := by
    have := e.property
    by_contra! u
    have t : (e:ℕ) = 1 := le_antisymm (Nat.le_of_lt_succ u) e.property
    exact b (by rw [t,pow_one]; exact z)
  by_cases h : 4 ≤ p
  · right
    exact (show 16 ≤ 4^2 by decide).trans ((Nat.pow_le_pow_left h 2).trans
      (Nat.pow_le_pow_right (by omega : 0 < p) a))
  rw [show p = 3 by omega]
  by_cases l : (e:ℕ) = 2
  · exact .inl (by rw [l]; decide)
  exact .inr ((show 16 ≤ 3^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))

end QIso.Supplement.FiveDegree
