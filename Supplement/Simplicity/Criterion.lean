import Quasigroup.PerfectResidue
import Quasigroup.Diagonal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Simplicity from central kernels

A nonabelian image of the perfect group detects every proper
normal subgroup of its central quotient. This form applies in
arbitrary characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Subgroup Separation Diagonal
universe v
variable {G : Type v} [Group G]

theorem simple_of_kernel (d : Perfect (⊤ : Subgroup G))
    (nz : ∃ g : G, g ≠ 1)
    (small : ∀ (T : Type v) [Group T] (f : G →* T), Function.Surjective f →
      Nonabelian T → f.ker ≤ center G) : IsSimpleGroup (G ⧸ center G) := by
  let π := QuotientGroup.mk' (center G)
  have onto := QuotientGroup.mk'_surjective (center G)
  have z : ∃ g : G, g ∉ center G := by
    by_contra! q
    have k : (⊤ : Subgroup G) ≤ ⊥ := by
      rw [←d]
      apply Subgroup.commutator_le.mpr
      intro a _ b _
      exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (q b) a))
    obtain ⟨g,t⟩ := nz
    exact t (Subgroup.mem_bot.mp (k (Subgroup.mem_top g)))
  obtain ⟨g,n⟩ := z
  letI : Nontrivial (G ⧸ center G) :=
    ⟨π g,1,fun e => n ((QuotientGroup.eq_one_iff g).mp e)⟩
  constructor
  intro H h
  let f := (QuotientGroup.mk' H).comp π
  have surj : Function.Surjective f := (QuotientGroup.mk'_surjective H).comp onto
  by_cases t : Nonabelian ((G ⧸ center G) ⧸ H)
  · left
    apply bot_unique
    intro a m
    obtain ⟨b,rfl⟩ := onto a
    have k : b ∈ f.ker := (QuotientGroup.eq_one_iff (π b)).mpr m
    exact (QuotientGroup.eq_one_iff b).mpr (small _ f surj t k)
  right
  have p := d.image f
  rw [map_top_of_surjective f surj] at p
  have zero : (⊤ : Subgroup ((G ⧸ center G) ⧸ H)) ≤ ⊥ := by
    rw [←p]
    apply commutator_le.mpr
    intro a _ b _
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Classical.byContradiction fun q => t ⟨a,b,q⟩))
  exact top_unique (fun a _ => (QuotientGroup.eq_one_iff a).mp (Subgroup.mem_bot.mp
    (zero (mem_top _))))

theorem no_class_two (d : Perfect (⊤ : Subgroup G)) (na : Nonabelian G)
    (h : ∀ a b : G, ⁅a,b⁆ ∈ center G) : False := by
  have e : (⊤ : Subgroup G) ≤ center G := by
    rw [←d]
    exact commutator_le.mpr (fun a _ b _ => h a b)
  obtain ⟨a,b,t⟩ := na
  exact t (mem_center_iff.mp (e (mem_top b)) a)

end QIso.Supplement.Simplicity
