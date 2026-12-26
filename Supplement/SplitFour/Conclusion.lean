import Supplement.SplitFour.Stabilizer

/-!
# The split orthogonal exception

In small fields solvability of the full isometry group
precludes a nonabelian simple projectivization. In larger
fields the normalizer argument gives a linear cover under the
simplicity assumption.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]
open FixedPair
variable (C : Chart O 2)
local notation "S" => SpecialLinearGroup (Fin 2) K

variable [Finite K] [Finite V]

include C in
theorem soluble (n : NoLong O) (dim : finrank K V = 4) (q : Nat.card K ≤ 3) :
    IsSolvable (fullGroup O) := by
  letI := Implementer.finiteLinear K V
  exact SplitFour.inside _ _ (in_full C n) (solvable C n q)
    ((count C n dim).trans (Nat.mul_le_mul_right _ (by omega)))

omit [Finite K] in
theorem no_long (P : Pair O) (h : ¬ SplitCase O) : NoLong O := by
  unfold SplitCase Hyperbolic.Twisted at h
  push_neg at h
  obtain ⟨x,u⟩ := h.2
  obtain ⟨τ,t,p⟩ := BinaryForm.polarization h.1 u
  intro a m
  have j : Singular O P.v := ⟨P.vv,P.qv⟩
  have k : Singular O P.u := ⟨P.uu,P.qu⟩
  obtain ⟨g,v,r⟩ := m.realize k
  have b := (Conic.Data.null_iff _).mpr (j.image v)
  have l : O.B P.u P.v = 1 := by
    apply mul_left_cancel₀ t
    have y := p P.u P.v
    rw [add_comm P.u,p,P.vu] at y
    exact add_left_cancel (y.symm.trans (by rw [add_comm (O.N P.v)]))
  rw [r,l,mul_one,p,O.homogeneous,(Conic.Data.null_iff _).mpr j,
    (Conic.Data.null_iff _).mpr k,mul_zero,zero_add,zero_add,O.B.scale,P.vu,mul_one] at b
  exact (mul_eq_zero.mp b).resolve_left t

variable [IsSimpleGroup T]

include C in
theorem orthogonal (dim : finrank K V = 4) (n : NoLong O)
    (e : T ≃* Projectivization (fullGroup O)) (na : Diagonal.Nonabelian T) : SLImage T := by
  by_cases q : 3 < Nat.card K
  · have a := (shape (planePair C 0) n).1
    let j (x : K) : {x : K // O.s.σ x = x} := ⟨x,a x⟩
    have u := (Nat.card_le_card_of_injective j
      (fun _ _ h => congrArg Subtype.val h)).trans (from_fixed O.s)
    exact FixedPair.no_long C q n (by omega) dim e
  exact (RankOne.nonsolvable e na (soluble C n dim (by omega))).elim

end QIso.Supplement.SplitFour
