import Supplement.PolarPair.Central
import Supplement.PolarPair.Exponent
import Supplement.PolarPair.Criterion
import Supplement.PolarIndex.Plane
import Supplement.LinearPair.Quotients

/-!
# Two generators in dimension at least nine

A signed cycle and a two-coordinate block generate the linear
subgroup. After separation it remains to find full translations
at two opposite points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
theorem pair_chart [Finite K] [Finite V]
    (C : Chart O n) (m : 4 ≤ n) (hi : 9 ≤ finrank K V) (few : finrank K C.W ≤ 2)
    (ani : Anisotropic C) :
    ∃ a b : Recognition.Derived O, Subgroup.closure {a,b} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨B⟩ := packet C m hi few ani
  have z : Reserved C B.matrix := by
    intro i h
    let j : Fin 4 := ⟨i.val,by omega⟩
    have r : site m j = i := Fin.ext rfl
    rw [←r]
    exact ⟨B.fix_E (by intro e; have : (2 : ℕ) = i.val := congrArg Fin.val e; omega),
      B.fix_F (by intro e; have : (3 : ℕ) = i.val := congrArg Fin.val e; omega)⟩
  apply criterion (by omega) (by omega) z B.mem B.power
  intro H l h s
  obtain ⟨x,y⟩ := B.points l h s
  exact ⟨_,_,by simp [FE],y,x⟩

theorem derived_pair [Finite K] [Finite V]
    (hi : 9 ≤ finrank K V) :
    ∃ a b : Recognition.Derived O, Subgroup.closure {a,b} = ⊤ := by
  obtain ⟨n,C,few,ani⟩ := maximal_chart O
  have r := C.rank
  exact pair_chart C (by omega) hi few ani

theorem pair [Finite K] [Finite V] (hi : 9 ≤ finrank K V) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ :=
  pair_image _ (QuotientGroup.mk'_surjective (Subgroup.center (Recognition.Derived O)))
    (derived_pair hi)

end QIso.Supplement.PolarPair
