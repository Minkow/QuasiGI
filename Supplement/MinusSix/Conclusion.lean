import Supplement.MinusSix.Generators
import Supplement.RankThree.Conclusion

/-!
# The dichotomy in dimension six

A third hyperbolic plane gives the three-plane construction.
Otherwise the involution is trivial and the remaining two-space
is anisotropic. Only fields of orders two and three remain.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable [Finite K] [Finite V]

omit [Finite V] in
theorem ordinary (r : ¬ LowPolar.SplitCase O) (k : ¬ FixedPair.Enough O.s) :
    Ordinary O ∧ Small K := by
  have q : ∀ a, O.s.σ a = a :=
    fun a => Classical.byContradiction (fun t => r (Or.inl ⟨a,t⟩))
  have s := Mirror.small_field k q
  obtain ⟨x,n⟩ := not_forall.mp (show ¬ ∀ x, O.N x = 0 from fun m => r (Or.inr m))
  have h := O.eigen x
  rw [q] at h
  refine ⟨⟨q,mul_right_cancel₀ n (h.trans (one_mul _).symm),?_⟩,s⟩
  intro t
  rcases s with u|u
  · exact (n (by simp [Model.N,t,binary_self O u])).elim
  exact SmallDegree.prime_odd (by rw [u]; decide) (by omega)

omit [Finite K] in
theorem extend (P : Pair O) (R : Pair P.residual) (w : R.part.rest)
    (n : w ≠ 0) (u : R.residual.N w = 0) : Nonempty (Chart O 3) := by
  obtain ⟨b,q⟩ := R.residual.vanishes u
  obtain ⟨y,l⟩ := R.residual.unit n
  obtain ⟨a,f,g,r⟩ := R.residual.adjust b q l
  let L : Pair R.residual := ⟨w,_,b,g,f,q,r⟩
  exact ⟨Polar.step P (Polar.step R (Polar.step L (blank L.residual)))⟩

theorem six {T : Type v} [Group T] [IsSimpleGroup T] (d : finrank K V = 6)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases k : FixedPair.Enough O.s
  · exact FixedPair.pair (by omega) d.le k e
  by_cases j : Nonempty (Chart O 3)
  · exact RankThree.pair j.some d e
  have t : ¬ LowPolar.SplitCase O := fun q => j (LowPolar.full_chart q 3 (by omega))
  obtain ⟨r,s⟩ := ordinary t k
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  obtain ⟨R⟩ := PolarIndex.pair P.residual (by have := P.rank; omega)
  exact nonsplit P R r s d (fun w n m => j (extend P R w n m)) e

end QIso.Supplement.MinusSix
