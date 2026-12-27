import Supplement.Recognition.Closure
import Supplement.FullDegree.Binary

/-!
# A common opposite on the tangent hyperplane

Given a singular point opposite to two others, find a second such
point perpendicular to the first. Over the binary field the space
has even dimension, and the common perpendicular of all three
points contains a nonzero singular vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {X Y Z T : PolarPoint O}

variable [Finite K] [Finite V]

omit [Finite K] in
theorem free_scalar (big : Nat.card K ≠ 2) {a b : K} (t : a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ a + c * b ≠ 0 := by
  by_contra! h
  have n : b ≠ 0 := by
    intro e
    apply t
    simpa only [e,mul_zero,add_zero] using h 1 one_ne_zero
  apply big
  apply (Nat.card_eq_two_iff' (0 : K)).mpr
  exact ⟨1,one_ne_zero,fun x u => mul_right_cancel₀ n
    (add_left_cancel ((h x u).trans (h 1 one_ne_zero).symm))⟩

variable (hi : PolarRange O)
include hi

theorem tangent (a : ¬ Orth Z X) (b : ¬ Orth Z Y) :
    ∃ r, r ≠ 0 ∧ Singular O r ∧ O.B Z.vec r = 0 ∧ O.B X.vec r = 0 ∧
      O.B Y.vec Z.vec + O.B Y.vec r ≠ 0 := by
  have i : O.B X.vec Z.vec ≠ 0 := fun e => a (Orth.flip e)
  have j : O.B Y.vec Z.vec ≠ 0 := fun e => b (Orth.flip e)
  by_cases q : Nat.card K = 2
  · let U := plane K X.vec Y.vec ⊔ K ∙ Z.vec
    have five : 5 ≤ finrank K V := hi.resolve_right fun h => by have := h.2.2; omega
    have d : 3 ≤ finrank K (perp O.B U) := by
      obtain ⟨k,t⟩ := FullDegree.binary_even O q
      have u : finrank K U ≤ 3 :=
        (grow (plane K _ _) _).trans (by have := plane_size K X.vec Y.vec; omega)
      have := codimension O.B U
      omega
    obtain ⟨r,l,n,p⟩ := FullDegree.binary_zero O q d
    refine ⟨r,n,⟨FullDegree.binary_self O q _,p⟩,O.B.flip_zero (l _
      (Submodule.mem_sup_right (mem_span_singleton_self _))),
      O.B.flip_zero (l _ (Submodule.mem_sup_left (plane_L K _ _))),?_⟩
    rwa [O.B.flip_zero (l _ (Submodule.mem_sup_left (plane_R K _ _))),add_zero]
  obtain ⟨P,l,m⟩ := hi.spare Z.vec
  rw [←Z.span_eq] at l m
  let c := -(O.B X.vec P.u / O.B X.vec Z.vec)
  let r := P.u + c • Z.vec
  have k := l _ Z.mem
  have s : Singular O r :=
    (show Singular O P.u from ⟨P.uu,P.qu⟩).add (Z.good.scale c) (by rw [O.B.scale,k,mul_zero])
  have n : r ≠ 0 := by
    intro e
    have t : O.B P.v r = 1 := by dsimp only [r]; rw [O.B.add,O.B.scale,P.vu,m _ Z.mem,mul_zero,add_zero]
    exact one_ne_zero (t.symm.trans (by rw [e,O.B.zero_right]))
  have u : O.B Z.vec r = 0 := by
    dsimp only [r]
    rw [O.B.add,O.B.scale,Z.good.1,O.B.flip_zero k,mul_zero,add_zero]
  have v : O.B X.vec r = 0 := by
    dsimp only [r,c]
    rw [O.B.add,O.B.scale,neg_mul,div_mul_cancel₀ _ i,add_neg_cancel]
  obtain ⟨d,e,f⟩ := free_scalar (b := O.B Y.vec r) q j
  refine ⟨d • r,smul_ne_zero e n,s.scale d,?_,?_,?_⟩
  · rw [O.B.scale,u,mul_zero]
  · rw [O.B.scale,v,mul_zero]
  rwa [O.B.scale]

theorem opposite_test (a : ¬ Orth Z X) (b : ¬ Orth Z Y) :
    ∃ T, ¬ Orth T X ∧ ¬ Orth T Y ∧ T ≠ Z ∧ Orth T Z := by
  obtain ⟨r,n,s,l,m,k⟩ := tangent hi a b
  have i : O.B X.vec Z.vec ≠ 0 := fun e => a (Orth.flip e)
  have t : O.B X.vec (Z.vec+r) ≠ 0 := by rwa [O.B.add,m,add_zero]
  have nz : Z.vec+r ≠ 0 := fun e => t (by rw [e,O.B.zero_right])
  let T : PolarPoint O := Point.ofVec K nz (Z.good.add s l)
  have mt : Z.vec+r ∈ T.line := Point.ofVec_mem K nz _
  refine ⟨T,fun h => t ((orth_rep X.nz nz X.mem mt).mp h.flip),?_,?_,
    (orth_rep nz Z.nz mt Z.mem).mpr (O.B.flip_zero (by rw [O.B.add,Z.good.1,l,zero_add]))⟩
  · intro u
    exact k ((O.B.add _ _ _).symm.trans ((orth_rep Y.nz nz Y.mem mt).mp u.flip))
  intro e
  rw [e] at mt
  have g : r ∈ Z.line := by simpa only [add_sub_cancel_left] using Z.line.sub_mem mt Z.mem
  obtain ⟨d,rfl⟩ := Z.coord g
  rw [O.B.scale] at m
  exact n (by rw [(mul_eq_zero.mp m).resolve_right i,zero_smul])

end QIso.Supplement.Recognition
