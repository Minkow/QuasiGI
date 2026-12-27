import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.End

/-!
# A cyclic vector in every quotient of the augmentation module

On an odd number of letters, use the successive edges of a cycle.
On an even number, fix a letter and use the differences from it as
the other letters cycle. Neither argument divides by the degree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Finset
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type w} [Field K] [Module K V] {I : Type t} [Fintype I]

def total (K : Type w) [Field K] (I : Type t) [Fintype I] : (I → K) →ₗ[K] K where
  toFun x := ∑ i, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c x := by
    change ∑ i, c • x i = c • ∑ i, x i
    rw [Finset.smul_sum]

abbrev Aug (K : Type w) [Field K] (I : Type t) [Fintype I] := LinearMap.ker (total K I)

def permute (σ : Equiv.Perm I) (x : Aug K I) : Aug K I :=
  ⟨fun i => x.val (σ.symm i), (σ.symm.sum_comp x.val).trans (LinearMap.mem_ker.mp x.property)⟩

theorem permute_apply (σ : Equiv.Perm I) (x : Aug K I) (i : I) :
    (permute σ x).val (σ i) = x.val i := congrArg x.val (σ.symm_apply_apply i)

def Induces (F : Aug K I →ₗ[K] V) (g : AddAut V) (σ : Equiv.Perm I) : Prop :=
  ∀ x, F (permute σ x) = g (F x)

def diff (K : Type w) [Field K] (i j : I) : Aug K I := by
  refine ⟨Pi.single i 1 - Pi.single j 1,LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub]
  change ∑ k, (Pi.single i (1 : K) : I → K) k - ∑ k, (Pi.single j (1 : K) : I → K) k = 0
  simp

theorem permute_diff (σ : Equiv.Perm I) (i j : I) :
    permute σ (diff K i j) = diff K (σ i) (σ j) := by
  apply Subtype.ext
  funext x
  obtain ⟨z,rfl⟩ := σ.surjective x
  rw [permute_apply]
  simp [diff,Pi.single_apply]

theorem expansion (j : I) (x : Aug K I) : ∑ i, x.val i • diff K i j = x := by
  apply Subtype.ext
  change (Aug K I).subtype (∑ i, x.val i • diff K i j) = x.val
  rw [map_sum]
  have t : ∑ i, x.val i = 0 := LinearMap.mem_ker.mp x.property
  have eq (i : I) : (Aug K I).subtype (x.val i • diff K i j) =
      Pi.single i (x.val i) - x.val i • (Pi.single j (1 : K) : I → K) := by
    rw [map_smul]
    change x.val i • ((Pi.single i (1 : K) - Pi.single j (1 : K)) : I → K) = _
    rw [smul_sub]
    congr 1
    funext z
    by_cases h : z = i <;> simp [Pi.single_apply,h]
  simp only [eq,sum_sub_distrib,univ_sum_single,←Finset.sum_smul,t,zero_smul,sub_zero]

open Equiv Perm Finset

theorem odd_cycle (S : Finset I) (odd : S.card % 2 = 1) :
    ∃ σ : Perm I, σ.IsCycleOn S ∧ σ.sign = 1 ∧ ∀ x ∉ S, σ x = x := by
  obtain ⟨σ,s,sub⟩ := S.exists_cycleOn
  have outside (i) (h : i ∉ S) : σ i = i :=
    by_contra fun a => h (sub (mem_support.mpr a))
  refine ⟨σ,s,?_,outside⟩
  have id : σ^S.card = 1 := by
    apply Perm.ext
    intro i
    by_cases k : i ∈ S
    · exact s.pow_card_apply k
    exact pow_apply_eq_self_of_apply_eq_self (outside i k) _
  have t := congrArg (sign : Perm I →* ℤˣ) id
  rw [map_pow,map_one,show S.card = 2*(S.card/2)+1 by omega,
    pow_succ,pow_mul,sq,Int.units_mul_self,one_pow,one_mul] at t
  exact t

omit [Fintype I] in
theorem along_cycle {S : Finset I} {σ : Perm I} (s : σ.IsCycleOn S)
    {i : I} (hi : i ∈ S) (p : I → Prop) (a : p i) (step : ∀ j, p j → p (σ j)) :
    ∀ j ∈ S, p j := by
  have t (n : ℕ) : p ((σ^n) i) := by
    induction n with
    | zero => rw [pow_zero]; exact a
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact step _ ih
  intro j hj
  obtain ⟨n,_,rfl⟩ := s.exists_pow_eq hi hj
  exact t n

/-- The only submodule containing this vector and closed under the
given permutation is the whole quotient. -/
def CyclicVector (D : Type w) [Field D] [Module D V] (g : AddAut V) (x : V) : Prop :=
  ∀ L : Submodule D V, x ∈ L → (∀ y ∈ L, g y ∈ L) → L = ⊤

variable {F : Aug K I →ₗ[K] V} {ρ : G →* AddAut V}

theorem differences_span (onto : Function.Surjective F) (i : I)
    {L : Submodule K V} (h : ∀ j, F (diff K j i) ∈ L) : L = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := onto y
  rw [←expansion i x,map_sum]
  apply L.sum_mem
  intro j _
  rw [map_smul]
  exact L.smul_mem _ (h j)

theorem cycle_span (onto : Function.Surjective F) (σ : Perm I)
    (s : σ.IsCycleOn (univ : Finset I)) (i : I)
    {L : Submodule K V} (edges : ∀ j, F (diff K (σ j) j) ∈ L) : L = ⊤ := by
  have step (j : I) : diff K (σ j) i = diff K (σ j) j + diff K j i := by
    apply Subtype.ext
    exact (sub_add_sub_cancel _ _ _).symm
  apply differences_span onto i
  have zero : F (diff K i i) ∈ L := by
    rw [show diff K i i = 0 from Subtype.ext (sub_self _),map_zero]
    exact L.zero_mem
  have a := along_cycle s (mem_univ i) (fun j => F (diff K j i) ∈ L) zero
    (fun j hj => by
      dsimp only
      rw [step,map_add]
      exact L.add_mem (edges j) hj)
  exact fun j => a j (mem_univ _)

/-- Only surjectivity and the existence of lifts of even permutations
are required. There is no hypothesis on the kernel or characteristic. -/
theorem cyclic_quotient (two : 2 ≤ Fintype.card I)
    (onto : Function.Surjective F) (lift : ∀ σ : Perm I, σ.sign = 1 → ∃ g, Induces F (ρ g) σ) :
    ∃ (a : G) (u : V), CyclicVector K (ρ a) u := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
  obtain ⟨i,j,ij⟩ := exists_pair_ne I
  by_cases odd : Fintype.card I % 2 = 1
  · obtain ⟨σ,s,even,_⟩ := odd_cycle (univ : Finset I) (by rwa [card_univ])
    obtain ⟨a,t⟩ := lift σ even
    refine ⟨a,F (diff K (σ i) i),fun L h stable => cycle_span onto σ s i ?_⟩
    have all := along_cycle s (mem_univ i) (fun l => F (diff K (σ l) l) ∈ L) h
      (fun l e => by simpa only [←t _,permute_diff] using stable _ e)
    exact fun l => all l (mem_univ _)
  let S := (univ : Finset I).erase i
  have sz : S.card % 2 = 1 := by
    rw [show S = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
    omega
  obtain ⟨σ,s,even,off⟩ := odd_cycle S sz
  obtain ⟨a,t⟩ := lift σ even
  have fix := off i (notMem_erase _ _)
  refine ⟨a,F (diff K j i),fun L h stable => differences_span onto i ?_⟩
  have all := along_cycle s (mem_erase.mpr ⟨ij.symm,mem_univ j⟩)
    (fun l => F (diff K l i) ∈ L) h
    (fun l e => by simpa only [←t _,permute_diff,fix] using stable _ e)
  intro l
  by_cases e : l = i
  · rw [e,show diff K i i = 0 from Subtype.ext (sub_self _),map_zero]
    exact L.zero_mem
  exact all l (mem_erase.mpr ⟨e,mem_univ _⟩)

/-- Two intertwiners with a common target action agree as soon as they
agree on the cyclic vector. -/
theorem CyclicVector.ext {g b : AddAut V} {x : V} (c : CyclicVector K g x)
    (f h : V ≃ₗ[K] V) (hf : ∀ y, f (g y) = b (f y))
    (hh : ∀ y, h (g y) = b (h y)) (e : f x = h x) : f = h := by
  let L := LinearMap.ker (f.toLinearMap - h.toLinearMap)
  have eq (y : V) : y ∈ L ↔ f y = h y := by
    simp [L,LinearMap.mem_ker,sub_eq_zero]
  have t := c L ((eq _).mpr e) (fun y hy => (eq _).mpr (by rw [hf,hh,(eq y).mp hy]))
  exact LinearEquiv.ext fun y => (eq y).mp (t.symm ▸ Submodule.mem_top)

end QIso.Supplement.Deletion
