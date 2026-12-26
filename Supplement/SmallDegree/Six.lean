import Supplement.FullDegree.Binary

/-!
# Quadratic levels in a binary six-space

A level has at least 28 vectors. A union containing the levels of
all nonzero vectors of a three-space has at least 36 vectors.
The argument does not prescribe the Witt index.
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
open FullDegree

variable [Finite K] [Finite V] {U : Submodule K V}

theorem six (O : Model K V) (q : Nat.card K = 2) (d : finrank K V = 6) (x : V) :
    28 ≤ Nat.card (Shell O x) := by
  obtain ⟨U,r,t,p⟩ := room O 2 (by omega)
  by_cases l : 3 ≤ finrank K U
  · have b : 8 ≤ Nat.card K ^ finrank K U := by
      rw [q]
      exact (show 8 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) l)
    have a := wide_shell (O := O) (U := U) (c := 7) ⟨t,p⟩ b (by omega) x
    rw [q,d] at a
    omega
  have b := binary_shell x q (O := O) (U := U) ⟨t,p⟩ (Or.inl (by omega))
  rw [d,show finrank K U = 2 by omega] at b
  omega

theorem three_space (q : Nat.card K = 2) (d : finrank K V = 6) (m : O.marked = true)
    (h : 3 ≤ finrank K U) (S : Set V)
    (a : ∀ x ∈ U, x ≠ 0 → ∀ z : Shell O x, z.val ∈ S) : 36 ≤ Nat.card S := by
  obtain ⟨x,hx,nx,z⟩ := binary_zero O q h
  by_cases t : ∀ y ∈ U, O.q y = 0
  · have b : Totally O U := by
      refine ⟨?_,t⟩
      intro v hv w hw
      have l := t _ (U.add_mem hv hw)
      rwa [(O.extra m).2.2,t v hv,t w hw,zero_add,zero_add] at l
    have f := b.small
    have l := binary_shell x q b (Or.inr z)
    rw [d,show finrank K U = 3 by omega] at l
    have e : Nat.card (Shell O x) ≤ Nat.card S :=
      Nat.card_le_card_of_injective (fun v => ⟨v.val,a x hx nx v⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun u : S => u.val) h))
    omega
  push_neg at t
  obtain ⟨y,hy,v⟩ := t
  have ny : y ≠ 0 := fun e => v (e.symm ▸ q_origin O)
  have all (u : V) : u ∈ S := by
    by_cases k : O.q u = 0
    · exact a x hx nx ⟨u,(binary_self O q _).trans (binary_self O q _).symm,k.trans z.symm⟩
    exact a y hy ny ⟨u,(binary_self O q _).trans (binary_self O q _).symm,
      (binary_one q k).trans (binary_one q v).symm⟩
  have w : Nat.card V ≤ Nat.card S := Nat.card_le_card_of_injective (fun u : V => (⟨u,all u⟩ : S))
    (fun _ _ e => congrArg Subtype.val e)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),d,q] at w
  omega

end QIso.Supplement.SmallDegree
