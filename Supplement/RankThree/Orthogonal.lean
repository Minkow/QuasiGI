import Supplement.RankThree.Adjacent
import Supplement.SmallDegree.Central

/-!
# Two generators for the split six-space without long roots

Separate the product of the local linear generator and the
conjugated root by their coprime orders. The argument uses no
field-size restriction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

theorem without_long (C : Chart O 3) (d : finrank K V = 6) (z : FixedPair.NoLong O)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨g,u,s⟩ := short_derived (by omega) (singE C 0) (singE C 1) (EE C _ _)
  obtain ⟨h,v,t⟩ := short_derived (by omega) (singF C 0) (singF C 1) (FF C _ _)
  have a := inside O u
  have b := inside O v
  have p := t.conj a
  have norm := (Recognition.Derived O).mul_mem ((Recognition.Derived O).mul_mem u v)
    ((Recognition.Derived O).inv_mem u)
  have k := p.slide.power ((singF C 0).image a) (by rw [a.1,FF])
  obtain ⟨x,y,w⟩ := combine_local (C := C) le_rfl
    (fun A m => ((block z (Or.inl s) a A m).mul_right (block z (Or.inr t) b A m)).mul_right
      (block z (Or.inl s) a A m).inv_right) norm k
  apply FixedPair.pair_of_two
  apply SmallRank.generates (Or.inl (by omega)) e [x,y]
  intro H _ c
  obtain ⟨l,m⟩ := w H (c x List.mem_cons_self) (c y (List.mem_cons_of_mem _ List.mem_cons_self))
  have r : ¬ Flat O := fun f => one_ne_zero (z 1 (SmallDegree.all_admit
    (SmallRank.planePair C 0) f 1))
  have p := regular d l (by decide : (2 : Fin 3) ≠ 1)
    (new_direction s a t l m b) (Or.inl r)
  exact ready l p m (outside s a t)

end QIso.Supplement.RankThree
