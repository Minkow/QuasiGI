import Supplement.RankOne.Powers

/-!
# Four generators in the two-dimensional split case

The available parameters contain the singular line itself. Its
perpendicular is just that line, so the only nontrivial
translations that remain are the long roots.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0

include C in
theorem plane [Finite V] [Finite K] [IsSimpleGroup T]
    (dim : finrank K V = 2) (s : SplitCase O) (large : 16 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : Generated T 4 := by
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  letI : Subsingleton C.W := finrank_zero_iff.mp (show finrank K C.W = 0 by
    have := C.rank
    omega)
  obtain ⟨d,n,b⟩ := direction P₀ s
  obtain ⟨x,y⟩ := IsCyclic.exists_monoid_generator (α := fixedUnits O.s)
  have k := (divU_iff _ _).mp x.property
  have t := LowPolar.derived P₀ x.val k
  obtain ⟨g,mg,p⟩ := long_at P₀ large b
  obtain ⟨f,mf,q⟩ := long_at P₀ large (times b (by rw [map_pow,k] :
    O.s.σ ((x.val : K)^2) = (x.val : K)^2))
  obtain ⟨h,mh,w⟩ := long_at (reverse P₀) large b
  apply generates (Or.inr ⟨d,n,b⟩) e [⟨_,t⟩,⟨g,mg⟩,⟨f,mf⟩,⟨h,mh⟩]
  intro H _ l
  have a : FullAt H O L := by
    refine ⟨nzE _ _,singE _ _,all_long (P := P₀) y n b (l _ List.mem_cons_self)
      ⟨_,l ⟨g,mg⟩ (by simp),p⟩ ⟨_,l ⟨f,mf⟩ (by simp),q⟩,?_⟩
    apply perpendicular C
    · intro j
      rw [Subsingleton.elim j 0]
      exact own _ _
    · exact fun j e => (e (Subsingleton.elim 0 j)).elim
    intro u
    rw [Subsingleton.elim u 0,map_zero]
    exact Submodule.zero_mem _
  refine ⟨_,a,_,l ⟨h,mh⟩ (by simp),?_⟩
  change O.B L (h L) ≠ 0
  have u : Long O R d h := w
  rw [u,FE,if_pos rfl,mul_one,O.B.add,EE,zero_add,O.B.scale,EF,if_pos rfl]
  exact mul_ne_zero n (neg_ne_zero.mpr (eta_ne O))

end QIso.Supplement.RankOne
