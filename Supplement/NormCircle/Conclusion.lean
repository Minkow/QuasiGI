import Supplement.NormCircle.Tail
import Supplement.ProjectiveLine.Chart
import Supplement.FixedPair.Second

/-!
# Two generators in dimension four

The first generator is a balanced product of a fixed square
diagonal and the rotation of the anisotropic plane. Use the
same translation times exchange as in dimension three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Polar Isometry
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {X : Type v} [AddCommGroup X] [Module K X]
  {P : Pair O} {g : V ≃ₗ[K] V}
open PolarPair SmallRank Trim Recognition
variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0
variable [Finite V] [Finite K]
variable {T : Type v} [Group T] [IsSimpleGroup T]

theorem nonsplit (dim : finrank K V = 4) (b : PolarPair.Anisotropic C)
    (r : FixedPair.Enough O.s) (h : ∀ x, O.s.σ x = x)
    (e : T ≃* Projectivization (fullGroup O)) :
    Generated T 2 := by
  obtain ⟨g,x,y,s,j,m,n⟩ := two_vectors C dim b h (FixedPair.large r)
  let B : ProjectiveLine.Chart K C.W := ⟨x,y,n,m⟩
  have w : finrank K C.W = 2 := by have := C.rank; omega
  obtain ⟨u,p⟩ := s.join
  apply RankOne.combine C (by omega) b r e x u
  intro H v
  obtain ⟨l,t⟩ := p H v
  refine ⟨l,fun a => ?_⟩
  have k := a.conj t (Recognition.inside O s.mem)
  have f : g L = L := s.first
  rw [f,j] at k
  have q (z : C.W) (o : HasSlide H O L (tail C z)) :
      tail C z ∈ growth H (singE C 0) :=
    ⟨E_tail _ _ _,fun c => l.multiply (E_tail _ _ _) (F_tail _ _ _) o (h c)⟩
  apply RankOne.full C (by omega) w.le b
  intro z
  obtain ⟨a',b',l'⟩ := B.expand w z
  rw [←l',map_add,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (q x a)) (Submodule.smul_mem _ _ (q y k))

theorem four (dim : finrank K V = 4) (r : FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases q : Nonempty (Chart O 2)
  · exact FixedPair.four q.some dim r e
  have i : ∀ x : K, O.s.σ x = x := by
    intro x
    by_contra y
    exact q (LowPolar.full_chart (Or.inl ⟨x,y⟩) 2 (by omega))
  obtain ⟨n,A,v,t⟩ := maximal_chart O
  have l := A.rank
  have a : n ≠ 2 := by intro k; subst n; exact q ⟨A⟩
  have j : n = 1 := by omega
  subst n
  exact FixedPair.pair_of_two (nonsplit A dim t r i e)

theorem small (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 6) (r : FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  rcases lo.eq_or_lt with d|d
  · exact FixedPair.pair_of_two (RankOne.three d.symm r e)
  by_cases v : finrank K V = 4
  · exact four v r e
  exact FixedPair.pair (by omega) hi r e

end QIso.Supplement.NormCircle
