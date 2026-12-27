import Supplement.Augmentation
import Supplement.PrimitiveSize
import Quasigroup.TraceCharacters

/-!
# The fully deleted permutation module over the matrix field

The kernel consists precisely of the constant vectors in the
augmentation space. This condition is imposed before restriction to the
prime field. We do not assume a descent of the quotient is already given.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module CyclicScan
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type w} [Field K] [Module K V]

theorem Dense.spans {ρ : G →* AddAut V} (d : Dense ρ K)
    (H : AddSubgroup V) (stable : ∀ g, ∀ x ∈ H, ρ g x ∈ H)
    {x : V} (hx : x ∈ H) (nx : x ≠ 0) : ∀ y, y ∈ H := by
  have st (r : AddMonoid.End V) (m : r ∈ operatorRing ρ) (z : V) (hz : z ∈ H) : r z ∈ H := by
    induction m using Subring.closure_induction generalizing z with
    | mem f h => obtain ⟨g,rfl⟩ := h; exact stable g z hz
    | zero => exact H.zero_mem
    | one => exact hz
    | add _ _ _ _ a b => exact H.add_mem (a z hz) (b z hz)
    | neg _ _ a => exact H.neg_mem (a z hz)
    | mul _ _ _ _ a b => exact a _ (b z hz)
  intro y
  obtain ⟨f,hf⟩ := SmallIndex.prescribed (K := K) x nx 1
  have e := st _ (d ((LinearMap.toSpanSingleton K V y).comp f)) x hx
  change f x • y ∈ H at e
  rwa [hf,one_smul] at e

namespace Deletion
variable {I : Type t} [Fintype I]

structure Model (ρ : G →* AddAut V) (F : Aug K I →ₗ[K] V) : Prop where
  letters : 5 ≤ Fintype.card I
  onto : Function.Surjective F
  ker : ∀ x, F x = 0 ↔ ∀ i j, x.val i = x.val j
  acts : ∀ g, ∃ σ, Induces F (ρ g) σ
  even : ∀ σ, σ.sign = 1 → ∃ g, Induces F (ρ g) σ

theorem diff_hit {i j : I} (h : i ≠ j) : (diff K i j).val i = 1 := by
  simp [diff,h]

theorem diff_miss {i j l : I} (a : l ≠ i) (b : l ≠ j) : (diff K i j).val l = 0 := by
  simp [diff,a,b]

theorem outside (A : Finset I) (h : A.card < Fintype.card I) : ∃ i, i ∉ A := by
  by_contra! t
  have r := Finset.card_le_card (show Finset.univ ⊆ A from fun i _ => t i)
  rw [Finset.card_univ] at r
  omega

theorem three (h : 5 ≤ Fintype.card I) : ∃ i j k : I, i ≠ j ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ I) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; omega)
  exact ⟨e 0,e 1,e 2,e.injective.ne (by decide),e.injective.ne (by decide),
    e.injective.ne (by decide)⟩

end Deletion
end QIso.Supplement
