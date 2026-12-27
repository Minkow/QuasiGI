import Supplement.Mirror.Cycle
import Supplement.Mirror.Hermitian

/-!
# Generation on a plane and three equal-length directions

This argument covers the small unitary five-spaces and the
ternary orthogonal five-space with the same signed cycle.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

theorem five (hi : PolarRange O) {z : Fin 3 → P.part.rest}
    (p : Axes P.residual.B z a) (d : finrank K P.part.rest = 3) (q : Determined O)
    (n : b ≠ 1) (k : O.s.σ b * b = 1) (s : Spans b)
    (l : FixedPair.NoLong O ∨ (Hyperbolic.Twisted O.s ∧ ¬ FixedPair.Enough O.s))
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨j,r⟩ := cycle hi p q
  obtain ⟨h,i,y,v,w⟩ := p.weights q (by decide : (1 : Fin 3) ≠ 0) n k
  have u : Pivot.Packed O P.u h := by
    rcases l with a|⟨a,t⟩
    · exact Pivot.empty a i _
    letI := Fintype.ofFinite K
    exact packed hi P t a i y.first (y.power p d)
  have o := conjugate w (show j (z 0).val = (1 : K) • (z 1).val by
    rw [one_smul,r.first]) one_ne_zero
  apply pair hi e (z 1) i y.first y.second u r.across (y.commutes (r.diag y) p d)
    v s n o (by simpa using n)
  exact fun _ _ _ _ m => r.spread m p d

theorem five_unitary (d : finrank K V = 5) (q : Hyperbolic.Twisted O.s)
    (r : ¬ FixedPair.Enough O.s) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨P⟩ := LowPolar.split_pair (O := O) (Or.inl q) (by omega)
  have t : finrank K P.part.rest = 3 := by have := P.rank; omega
  obtain ⟨a,z,p⟩ := unitary P q (by decide : 0 < 3) t
  obtain ⟨b,n,k,s⟩ := scalar r q
  exact five (Or.inl d.ge) p t (unmarked q) n k s (Or.inr ⟨q,r⟩) e

end QIso.Supplement.Mirror
