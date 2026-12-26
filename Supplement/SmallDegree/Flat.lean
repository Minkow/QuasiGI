import Supplement.SmallDegree.Labels
import Supplement.FullDegree.Conclusion
import Supplement.Index.PolarDegree
import Supplement.SmallRank.Difference

/-!
# Orbits of binary symplectic groups

A large translation orbit supplies a nonzero linear label. If
all translation orbits are short, the paired roots retain 28
characters and the stabilizer calculation pays twice for each
nontrivial one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

open MulAction

theorem smaller {G : Type u} [Group G] {X : Type w} [MulAction G X]
    [Finite X] {H U : Subgroup G} (s : H ≤ U) (x : X) :
    (stabilizer H x).index ≤ (stabilizer U x).index := by
  rw [Subgroup.index_eq_card,Subgroup.index_eq_card,
    ←Nat.card_congr (orbitEquivQuotientStabilizer H x),
    ←Nat.card_congr (orbitEquivQuotientStabilizer U x)]
  have i : MulAction.orbit H x ⊆ MulAction.orbit U x := by
    rintro y ⟨g,rfl⟩
    exact ⟨⟨g.val,s g.property⟩,rfl⟩
  exact Nat.card_le_card_of_injective (Set.inclusion i) (Set.inclusion_injective i)

variable [Finite K] [Finite V]

theorem roots {n : ℕ} (C : Chart O n) (a : Fin n) (hi : 5 ≤ finrank K V) :
    let D := Isometric.frame C a
    let P := SmallRank.reverse (SmallRank.planePair C a)
    Root.group (D.root hi) ≤ group P := by
  let D := Isometric.frame C a
  let P := SmallRank.reverse (SmallRank.planePair C a)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨b,i,t,rfl⟩
  have u : O.B P.u (t • D.v b i) = 0 := by
    change O.B D.x (t • D.v b i) = 0
    rw [O.B.scale,D.orth,mul_zero]
  have v : O.B P.v (t • D.v b i) = 0 := by
    change O.B ((-O.s.η) • E C a) (t • D.v b i) = 0
    have h : O.B (E C a) (D.v b i) = 0 := by
      cases b
      · exact EE C _ _
      · change O.B (E C a) (F C i.val) = 0
        simp [EF,i.property.symm]
    rw [O.B.scale_left,O.B.scale,h,mul_zero,mul_zero]
  have m : t • D.v b i ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • P.u + y.2 • P.v) (t • D.v b i) = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,u,v,mul_zero,mul_zero,zero_add]
  exact ⟨⟨_,m⟩,0,(D.short hi b i t).slide⟩

variable (P : Pair O) {X : Type w} [MulAction (Recognition.Derived O) X] [Finite X]
variable (d : finrank K V = 8) (q : Nat.card K = 2)
include d q

theorem flat_large (h : Flat O) (x : X) (b : 2 < (stabilizer (group P) x).index) :
    64 ≤ Nat.card X := by
  let A := stabilizer (group P) x
  let L := annihilator P (binary_prime q) A
  have w : width O ≤ 2 := by
    rw [←q]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have a : 2 < Nat.card L * 2 :=
    (b.trans_le (index_bound P (binary_prime q) A)).trans_le (Nat.mul_le_mul_left _ w)
  letI : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,n⟩ := exists_ne (0 : L)
  have hi : 7 ≤ finrank K V := by omega
  have l := saturated P X (by omega) (included P (binary_prime q) X x z.property) (fun e => n (Subtype.ext e))
  have all (u : P.part.rest) : u ∈ seen P X :=
    l ⟨u,((h u.val).1.trans (h z.val.val).1.symm),((h u.val).2.trans (h z.val.val).2.symm)⟩
  have f : Nat.card P.part.rest ≤ Nat.card (seen P X) :=
    Nat.card_le_card_of_injective (fun u => ⟨u,all u⟩) (fun _ _ e => congrArg Subtype.val e)
  have k := P.rank
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P.part.rest),q,
    show finrank K P.part.rest = 6 by omega] at f
  exact f.trans (capacity P X (by omega) (binary_prime q))

theorem flat (h : Flat O)
    (k : (toPermHom (Recognition.Derived O) X).ker ≤ Subgroup.center (Recognition.Derived O)) :
    54 ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  obtain ⟨n,e,⟨C⟩⟩ := FullDegree.split h
  have hi : 5 ≤ finrank K V := by omega
  let a : Fin n := ⟨0,by omega⟩
  have b : Nat.card (ExceptAt a) = 3 := by rw [except_card,Nat.card_fin]; omega
  haveI : Nontrivial (ExceptAt a) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let P := SmallRank.reverse (SmallRank.planePair C a)
  by_cases s : ∀ x : X, (stabilizer (group P) x).index ≤ 2
  · let D := Isometric.frame C a
    let i := Classical.arbitrary (ExceptAt a)
    have u := Isometric.visible (D.paired hi) i (D.nonidentity hi false i) k
    obtain ⟨Z,_,_,c,r⟩ := Root.support_size (D.laws hi) (D.central hi) (D.paired hi) u
    have t : 28 ≤ Nat.card (Support (Root.group (D.root hi)) X Z) := by
      rw [q,b] at r
      exact r
    have z := short_orbits c (fun x : X => (smaller (roots C a hi) x).trans (s x))
    change 2 * (Nat.card (Support (Root.group (D.root hi)) X Z)-1) ≤ _ at z
    omega
  push_neg at s
  obtain ⟨x,hx⟩ := s
  exact le_trans (by decide) (flat_large P d q h x hx)

end QIso.Supplement.SmallDegree
