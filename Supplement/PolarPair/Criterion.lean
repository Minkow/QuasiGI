import Supplement.PolarPair.Central
import Supplement.PolarPair.Orbit
import Supplement.Simplicity.Generation

/-!
# Generating the derived group before quotienting

Move one full translation group to each singular line. The
translation generation theorem then gives the entire derived group.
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
  {g : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

theorem FullAt.contains (a : FullAt H O x) (sub : H ≤ fullGroup O)
    (i : g ∈ fullGroup O) (k : Simplicity.At O x g) : g ∈ H := by
  obtain ⟨v,c,e,s⟩ := k
  exact prescribe (available (a.all v e)) a.sing a.nz e sub a.long s i

theorem by_points [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
    (sub : H ≤ Recognition.Derived O) (p : O.B x z ≠ 0)
    (a : FullAt H O x) (b : FullAt H O z) : Recognition.Derived O ≤ H := by
  have k := sub.trans (inside O)
  rw [←Simplicity.generates hi O]
  apply (Subgroup.closure_le _).mpr
  rintro t ⟨i,y,n,s,u⟩
  obtain ⟨c,nc,m⟩ := everywhere a b k p n s
  apply m.contains k (inside O i)
  exact Simplicity.At.rescale (inv_ne_zero nc) (by rwa [inv_smul_smul₀ nc])

open Trim
variable {n : ℕ} {C : Chart O n} {m : 4 ≤ n}

theorem Packet.criterion [Finite K] [Finite V] (B : Packet C m) (hi : 7 ≤ finrank K V)
    {a b : V ≃ₗ[K] V}
    (u : a ∈ Recognition.Derived O) (v : b ∈ Recognition.Derived O)
    (p : ∀ H : Subgroup (V ≃ₗ[K] V), a ∈ H → b ∈ H →
      ContainsLinear C H ∧ B.matrix ∈ H) :
    ∃ r s : Recognition.Derived O, Subgroup.closure {r,s} = ⊤ := by
  let D := Recognition.Derived O
  let r : D := ⟨a,u⟩
  let s : D := ⟨b,v⟩
  let L := Subgroup.closure ({r,s} : Set D)
  let J := L.map D.subtype
  have sub : J ≤ D := map_subtype_le L
  have ra : a ∈ J := ⟨r,Subgroup.subset_closure (by simp),rfl⟩
  have sb : b ∈ J := ⟨s,Subgroup.subset_closure (by simp),rfl⟩
  obtain ⟨lin,k⟩ := p J ra sb
  obtain ⟨x,y⟩ := B.points lin k (sub.trans (inside O))
  have f : O.B (F C (site m 0)) (E C (site m 0)) ≠ 0 := by simp [FE]
  have t := by_points hi sub f y x
  refine ⟨r,s,top_unique ?_⟩
  intro g _
  exact (Subgroup.mem_map_iff_mem (f := D.subtype) D.subtype_injective).mp (t g.property)

end QIso.Supplement.PolarPair
