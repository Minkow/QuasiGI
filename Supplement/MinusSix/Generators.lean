import Supplement.MinusSix.Seed

/-!
# Two generators on the nonsplit six-space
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

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

theorem Simplex.generators {p : I → P.part.rest} (t : Simplex P.residual p a)
    (r : Ordinary O) (s : Small K) (n : a ≠ 0) (d : finrank K P.part.rest = 4)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  have hi : PolarRange O := Or.inl (by have := P.rank; omega)
  obtain ⟨j,m,l⟩ := t.doubling r n hi
  obtain ⟨h,i,u,v,k⟩ := t.linear r n (Equiv.addRight 1)
  have k' : Acts p h (fun z => z+1) := k
  have y := normalizes t r s n d m l u v k'
  have q := translation y (inside O m.1) i
  apply Pivot.pair hi (singular_u P) (left P (seed K p)) (Pivot.empty r.no_long q _)
    m.1 m.nonzero e
  intro H _ b _ g c _ w o
  have z := Pivot.twice (singular_u P) (left P (seed K p)) w i u
    ((fullGroup O).mul_mem i i) (by rw [LinearEquiv.mul_apply,u,u]) b o y
    ((Commute.refl h).mul_right (Commute.refl h))
  rw [differences k'] at z
  exact recover t r s n d k' i u b z

theorem nonsplit (P : Pair O) (R : Pair P.residual) (r : Ordinary O) (s : Small K)
    (d : finrank K V = 6) (m : ∀ w, w ≠ 0 → R.residual.N w ≠ 0)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  have k : finrank K P.part.rest = 4 := by have := P.rank; omega
  have l : finrank K R.part.rest = 2 := by have := R.rank; omega
  have i := r.restrict P
  have b := i.restrict R
  obtain ⟨x,y,n,u,v⟩ := anisotropic b s l (fun w p t => m w p (b.zero t))
  obtain ⟨p,t⟩ := points_exist i s R u v
  exact t.generators r s n k e

end QIso.Supplement.MinusSix
