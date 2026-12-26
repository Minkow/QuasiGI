import Supplement.FixedPair.Combine
import Supplement.SmallRank.Split

/-!
# Two generators in dimensions five and six

Reserve only one hyperbolic pair. This works over every finite
field for which the fixed field has at least four elements.
The given image is assumed simple. No assumption on generators
of abstract simple groups is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Module Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}

variable {T : Type v} [Group T] [IsSimpleGroup T]

omit [IsSimpleGroup T] in
theorem pair_of_two (h : Generated T 2) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨L,k,p⟩ := h
  let first := L[0]?.getD 1
  let second := L[1]?.getD 1
  refine ⟨first,second,top_unique (p.ge.trans ?_)⟩
  apply Subgroup.closure_mono
  intro x u
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from u)
  have l : i.val = 0 ∨ i.val = 1 := by omega
  rcases l with t|t
  · left
    simp only [first,←t,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]
  right
  simp only [Set.mem_singleton_iff,second,←t,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]

theorem pair [Finite K] [Finite V]
    (lo : 5 ≤ finrank K V) (hi : finrank K V ≤ 6) (r : Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  obtain ⟨n,C,few,ani⟩ := maximal_chart O
  have d := C.rank
  have m : 2 ≤ n := by omega
  have a : Starter O.s (site m 0) := by
    have t : n = 2 ∨ n = 3 := by omega
    rcases t with rfl|rfl
    · exact two r
    exact three r
  have f : 1 < Nat.card (fixedUnits O.s) := lt_trans (by decide) r
  obtain ⟨B⟩ := packet C (site m 1) (Or.inr f)
    (fun z => by change 1+1 < n; omega) few ani
  have t : (site m 0).val < (site m 1).val := by change 0 < 1; decide
  obtain ⟨g,h,k⟩ := combine r a B.mem (B.before t).1 (B.before t).2 B.power
  apply pair_of_two
  apply generates (Or.inl (by omega)) e [g,h]
  intro H s u
  obtain ⟨l,b⟩ := k H (u g List.mem_cons_self)
    (u h (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ready B l b f t (s.trans (Recognition.inside O))

end QIso.Supplement.FixedPair
