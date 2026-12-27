import Supplement.Mirror.Return
import Supplement.Mirror.Hermitian

/-!
# Two generators for unitary four-spaces over small fixed fields

The opposite plane absorbs the transposition on the two
perpendicular axes. The root groups bring the transported
direction back without changing its residual coordinate.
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

variable [Finite K] [Finite V]

theorem double_swap {z : Fin 2 → P.part.rest}
    (hi : PolarRange O) (p : Axes P.residual.B z a) (q : Determined O) :
    ∃ j, Across P j ∧ j (z 0).val = (z 1).val ∧ j (z 1).val = (z 0).val := by
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have k : z 0 - z 1 ≠ 0 := by
    intro t
    have e := p.zero ne
    rw [sub_eq_zero.mp t,p.length] at e
    exact p.nz e
  have h := p.allowed ne
  obtain ⟨j,m,b⟩ := opposite hi k h (q.axis h) (p.fixed 0)
  exact ⟨j,m,b _ _ (p.diff' ne).symm,b _ _ (p.diff ne).symm⟩

theorem four {T : Type v} [Group T] [IsSimpleGroup T] (hi : PolarRange O)
    (d : finrank K V = 4) (q : Hyperbolic.Twisted O.s) (r : ¬ FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨P⟩ := LowPolar.split_pair (O := O) (Or.inl q) (by omega)
  have t : finrank K P.part.rest = 2 := by have := P.rank; omega
  obtain ⟨a,z,p⟩ := unitary P q (by decide : 0 < 2) t
  obtain ⟨j,m,f,g⟩ := double_swap hi p (unmarked q)
  obtain ⟨b,n,k,s⟩ := scalar r q
  obtain ⟨h,i,l,x,y⟩ := p.weights (unmarked q) (by decide : (0 : Fin 2) ≠ 1) n k
  have c : Diagonal P z (j*h*j⁻¹) := by
    apply l.conj m
    intro i
    by_cases a : i = 0
    · rw [a]
      exact ⟨1,1,one_ne_zero,by rw [one_smul,g]⟩
    rw [show i = 1 by omega]
    exact ⟨0,1,one_ne_zero,by rw [one_smul,f]⟩
  have a' := conjugate y (show j (z 1).val = (1 : K) • (z 0).val by rw [g,one_smul]) one_ne_zero
  apply pair hi e (z 0) i l.first l.second (packed hi P r q i l.first (l.power p t))
    m (l.commutes c p t) x s n a' (by simpa using n)
  intro H u w _ v o
  apply p.covers t
  intro j
  by_cases k : j = 0
  · rwa [k]
  rw [show j = 1 by omega]
  exact across_move u m v w q o f

end QIso.Supplement.Mirror
