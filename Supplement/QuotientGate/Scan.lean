import Supplement.QuotientGate.Probe

/-!
# A quotient traversal without quotient operations

Compress the two input lists once. The only tests in the scan are
membership tests in the cover. The stopping bound is computed there
but the representatives and query count use the index downstairs.
-/
set_option autoImplicit false
namespace QIso.Supplement.QuotientGate
open Short Separation Subgroup NormalGate
universe u v
variable {P : Type u} [Group P] {G : Type v} [Group G]
open Isolation
set_option maxHeartbeats 500000

def test (member : P → List P → Bool) (S D T : List P) (b : ℕ) :=
  probe member S (select member D) (select member T) b

def scan (member : P → List P → Bool) (S D T : List P) (b : ℕ) :=
  sweep (test member S D T b) S member (2^(b+1))

variable {f : P →* G} {S D T : List P} {b : ℕ} {N J : Subgroup G}
    {member : P → List P → Bool} [Finite P]
    (onto : Function.Surjective f) (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (room : Nat.card P < 2^(b+1)) (gen : groupOf S = ⊤)
    (den : groupOf D = f.ker) (span : groupOf (T.map f) = N) (R : Restriction N J)

include onto yes room gen den span R

theorem passes (g : P) :
    test member S D T b g = true ↔ g ∈ J.comap f := by
  have d := (Short.generates yes D).trans den
  have t : groupOf ((select member T).map f) = N := by
    rw [Sims.project,Short.generates yes,←Sims.project,span]
  exact recognizes onto yes room gen d t R g

theorem lists :
    scan member S D T b = (traverse gen (passes onto yes room gen den span R)
      yes (J.index_comap_of_surjective onto).le).lists :=
  sweep_eq gen (passes onto yes room gen den span R) yes
    (J.index_comap_of_surjective onto).le
    ((J.index_comap_of_surjective onto).symm.le.trans (NormalGate.bound room _))

theorem presented :
    let L := scan member S D T b
    L.1.length ≤ J.index ∧ Gluing.Patch.Covers (J.comap f) L.1 ∧
      groupOf L.2 = J.comap f ∧ 2^L.2.length ≤ Nat.card P := by
  dsimp only
  rw [lists onto yes room gen den span R]
  let U := traverse gen (passes onto yes room gen den span R)
    yes (J.index_comap_of_surjective onto).le
  refine ⟨U.few,U.cover,displayed U,?_⟩
  change 2^(U.keys.map _).length ≤ Nat.card P
  rw [List.length_map]
  exact U.short

theorem projected :
    let L := scan member S D T b
    Gluing.Patch.Covers J (L.1.map f) ∧ groupOf (L.2.map f) = J := by
  obtain ⟨_,c,g,_⟩ := presented onto yes room gen den span R
  refine ⟨?_,by rw [Sims.project,g,map_comap_eq_self_of_surjective onto]⟩
  intro x
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨t,h,a⟩ := c u
  refine ⟨f t,List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
  rw [mem_comap,map_mul,map_inv] at a
  exact a

/-- Each quotient coset occurs exactly once. The entries of the
actual list are elements of the cover. -/
theorem transversal :
    let L := (scan member S D T b).1
    Function.Bijective (fun i : Fin L.length => (f (L.get i) : G ⧸ J)) := by
  let L := (scan member S D T b).1
  let toCoset (i : Fin L.length) := (f (L.get i) : G ⧸ J)
  have sur : Function.Surjective toCoset := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨_,h,m⟩ := (projected onto yes room gen den span R).1 x
    obtain ⟨u,t,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
    exact ⟨i,QuotientGroup.eq.mpr m⟩
  exact sur.bijective_of_nat_card_le (by
    rw [Nat.card_fin,←J.index_eq_card]
    exact (presented onto yes room gen den span R).1)

theorem traffic :
    Schreier.trialCost (test member S D T b) S (2^(b+1)) ≤
        (J.index+1)*(2*S.length*J.index*J.index) ∧
    (Schreier.raw (test member S D T b) S (scan member S D T b).1).length ≤
        2*S.length*J.index := by
  have len := (presented onto yes room gen den span R).1
  exact ⟨Schreier.actual_queries len,by rw [Schreier.raw_count]; exact Nat.mul_le_mul_left _ len⟩

end QIso.Supplement.QuotientGate
