import Supplement.PolarPair.Central
import Supplement.PolarPair.Criterion
import Supplement.PolarIndex.Plane
import Supplement.LinearPair.Quotients

/-!
# Two generators in dimension at least seven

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
    (C : Chart O n) (m : 3 ≤ n) (hi : 7 ≤ finrank K V) (few : finrank K C.W ≤ 2)
    (ani : Anisotropic C) :
    ∃ a b : Recognition.Derived O, Subgroup.closure {a,b} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨B⟩ := packet C (site m 2) (Or.inl hi)
    (fun z => by change 2+1 < n; have := C.rank; omega) few ani
  apply criterion hi m B.reserved B.mem B.power
  intro H l h s
  have e : Packet.Edges C H := ⟨B.positive l h s,B.negative l h s⟩
  have x := B.full l h s (j := site m 0) (by change 0 < 2; decide) e
  obtain ⟨g,t,u⟩ := e.opposite (apart m (by decide : (2 : Fin 3) ≠ 0)) l
  have y := x.conj t (s t)
  rw [u] at y
  exact ⟨_,_,by simp [FE],y,x⟩

theorem derived_pair [Finite K] [Finite V]
    (hi : 7 ≤ finrank K V) :
    ∃ a b : Recognition.Derived O, Subgroup.closure {a,b} = ⊤ := by
  obtain ⟨n,C,few,ani⟩ := maximal_chart O
  have r := C.rank
  exact pair_chart C (by omega) hi few ani

theorem pair [Finite K] [Finite V] (hi : 7 ≤ finrank K V) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ :=
  pair_image _ (QuotientGroup.mk'_surjective (Subgroup.center (Recognition.Derived O)))
    (derived_pair hi)

end QIso.Supplement.PolarPair
