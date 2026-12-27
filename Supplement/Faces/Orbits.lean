import Supplement.Faces.Spaces

/-!
# At most two orbits at the last step

Align the common space one direction at a time. With only two
coordinates left, use three candidate extensions simultaneously.
The argument permits two distinct classes of maximal spaces.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

variable [Finite V] [Finite K] (hi : PolarRange O)

include hi in
theorem align (a : Totally O U) (b : Totally O L) (d : finrank K L ≤ finrank K U)
    (room : 2 * finrank K L + 1 ≤ finrank K V ∨ finrank K V = 4) : ∃ g : Derived O, L ≤ push g U := by
  generalize e : finrank K L = i at *
  induction i generalizing L with
  | zero =>
    letI : FiniteDimensional K L := Module.Finite.of_finite
    exact ⟨1,by rw [Submodule.finrank_eq_zero.mp e]; exact bot_le⟩
  | succ i ih =>
    obtain ⟨W,l,r⟩ := choose (U := L) (by omega : i ≤ finrank K L)
    obtain ⟨y,t,n⟩ := larger l (by omega)
    obtain ⟨f,p⟩ := ih (sub b l) r (by omega) (by omega)
    have u := dim f U
    obtain ⟨x,m,k⟩ := larger p (by omega)
    have h := swing hi (enlarge (total f a) p m k) (enlarge b l t n) (by omega)
    obtain ⟨g,j⟩ := carry h p m
    exact ⟨g*f,by rw [push_mul g f,successor l t n (by omega)]; exact j⟩

include hi in
theorem same (a : Totally O U) (b : Totally O L) (d : finrank K L = finrank K U)
    (room : 2 * finrank K L + 1 ≤ finrank K V ∨ finrank K V = 4) : Related O U L := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨g,h⟩ := align hi a b d.le room
  exact ⟨g,(Submodule.eq_of_le_of_finrank_eq h (d.trans (dim g U).symm)).symm⟩

omit [Finite K] in
theorem last (a : W ≤ U) (b : W ≤ L) (d : finrank K U = finrank K W + 1)
    (e : finrank K L = finrank K W + 1)
    (m : x ∈ U) (n : y ∈ L) (k : y ∉ W) (s : Swing O W x y) : Related O U L := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨g,h⟩ := carry s a m
  rw [←successor b n k e] at h
  exact ⟨g,(Submodule.eq_of_le_of_finrank_eq h (by rw [dim,d,e])).symm⟩

include hi in
theorem two (a : Totally O U) (b : Totally O L) {M : Submodule K V} (c : Totally O M)
    (d : finrank K L = finrank K U) (e : finrank K M = finrank K U) :
    Related O U L ∨ Related O U M ∨ Related O L M := by
  by_cases h : 2 * finrank K L + 1 ≤ finrank K V
  · exact Or.inl (same hi a b d (.inl h))
  have := hi.dim
  have t := a.small
  obtain ⟨W,l,r⟩ := choose (U := U) (Nat.sub_le (finrank K U) 1)
  have q := sub a l
  obtain ⟨f,p⟩ := align hi b q (by omega) (by omega)
  obtain ⟨g,j⟩ := align hi c q (by omega) (by omega)
  have du : finrank K U = finrank K W + 1 := by omega
  have dl := (dim f L).trans (d.trans du)
  have dm := (dim g M).trans (e.trans du)
  obtain ⟨x,m,n⟩ := larger l (by omega)
  obtain ⟨y,v,k⟩ := larger p (by omega)
  obtain ⟨z,u,o⟩ := larger j (by omega)
  have s : Related O L (push f L) := ⟨f,rfl⟩
  have w : Related O M (push g M) := ⟨g,rfl⟩
  rcases among_three hi (enlarge a l m n) (enlarge (total f b) p v k)
      (enlarge (total g c) j u o) with i|i|i
  · exact Or.inl ((last l p du dl m v k i).trans s.symm)
  · exact Or.inr (Or.inl ((last l j du dm m u o i).trans w.symm))
  exact Or.inr (Or.inr (s.trans ((last p j dl dm v u o i).trans w.symm)))

end QIso.Supplement.Faces
