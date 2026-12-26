import Supplement.Simplicity.Criterion
import Supplement.NaturalPerfect
import Supplement.LinearQuotient.Central
import Supplement.Realization.LinearCase

/-!
# Simple projective special linear groups

Use elementary generation in a basis to control a kernel. A
determinant-one displacement and perfection supply nontriviality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

open Realization
variable [Finite K] [Finite V]

theorem nonidentity (d : 2 ≤ finrank K V) (high : 2 < finrank K V ∨ 3 < Nat.card K) :
    ∃ g : Special K V, g ≠ 1 := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,m⟩ := Recognition.outside (U := (⊥ : Submodule K V)) (by rw [finrank_bot]; omega)
  obtain ⟨y,n⟩ := Recognition.outside (U := (K ∙ x : Submodule K V))
    (lt_of_le_of_lt (size_line K x) d)
  obtain ⟨g,_,c,ne,e⟩ := linear_match p high (y := y) m (fun h => n ((show (⊥ : Submodule K V) ≤ K ∙ x from bot_le) h))
  refine ⟨g,fun z => n ?_⟩
  rw [z] at e
  change x = c • y at e
  exact mem_span_singleton.mpr ⟨c⁻¹,by rw [e,inv_smul_smul₀ ne]⟩

theorem linear_kernel (high : 2 < finrank K V ∨ 3 < Nat.card K) {T : Type v} [Group T] (π : Special K V →* T)
    (onto : Function.Surjective π) (na : Diagonal.Nonabelian T) :
    π.ker ≤ Subgroup.center (Special K V) := by
  obtain ⟨f,e⟩ := special_range K V
  have r : f.range = Special K V := e.trans (special_derived_of high).symm
  let t := f.codRestrict (Special K V) (fun x => r ▸ show f x ∈ f.range from ⟨x,rfl⟩)
  have u : Function.Surjective t := by
    intro x
    obtain ⟨r,k⟩ := show x.val ∈ f.range by rw [r]; exact x.property
    exact ⟨r,Subtype.ext k⟩
  have b := SL.central (π := π.comp t) na (onto.comp u)
  intro x hx
  obtain ⟨a,rfl⟩ := u x
  have m := Subgroup.mem_center_iff.mp (b (show a ∈ (π.comp t).ker from hx))
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨c,rfl⟩ := u y
  rw [←map_mul,←map_mul,m]

theorem linear_simple (d : 2 ≤ finrank K V) (high : 2 < finrank K V ∨ 3 < Nat.card K) :
    IsSimpleGroup (LinearQuotient K V) := by
  have h : Separation.Perfect (⊤ : Subgroup (Special K V)) :=
    perfect_subgroup (by rw [Special,special_derived_of high]; exact special_perfect_of high)
  apply simple_of_kernel h _ (fun _ _ π onto na => linear_kernel high π onto na)
  by_contra! q
  have k : (⊤ : Subgroup (Special K V)) ≤ ⊥ := by
    rw [←h]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (q b) a))
  obtain ⟨g,t⟩ := nonidentity d high
  exact t (Subgroup.mem_bot.mp (k (Subgroup.mem_top g)))

end QIso.Supplement.Simplicity
