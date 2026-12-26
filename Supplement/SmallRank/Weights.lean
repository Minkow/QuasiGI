import Supplement.SmallRank.Shear

/-!
# A commuting diagonal on two hyperbolic pairs

A fixed-field square acts by the same scalar on both positive
directions and the reciprocal on both negative ones. This commutes
with the full embedded special linear group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open LowPolar
variable {A : Chart O 2} {g : Recognition.Derived O} {c : K}

structure Balanced (A : Chart O 2) (g : Recognition.Derived O) (c : K) : Prop where
  nz : c ≠ 0
  fix : O.s.σ c = c
  pos : ∀ i, g.val (E A i) = c • E A i
  neg : ∀ i, g.val (F A i) = c⁻¹ • F A i

theorem balanced (A : Chart O 2) (a : Kˣ) (f : O.s.σ a = (a : K)) :
    ∃ g, Balanced A g ((a : K)^2) := by
  let g (i : Fin 2) : Recognition.Derived O := ⟨_,derived (planePair A i) a f⟩
  refine ⟨g 0 * g 1,pow_ne_zero _ a.ne_zero,by rw [map_pow,f],?_,?_⟩
  · intro i
    change axis (planePair A 0) (a^2) (axis (planePair A 1) (a^2) (E A i)) = _
    rw [diag_E,map_smul,diag_E]
    fin_cases i <;> simp
  intro i
  change axis (planePair A 0) (a^2) (axis (planePair A 1) (a^2) (F A i)) = _
  rw [diag_F,map_smul,diag_F]
  fin_cases i <;> simp

theorem Balanced.pow (u : Balanced A g c) (m : ℕ) : Balanced A (g^m) (c^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨one_ne_zero,map_one _,fun _ => (one_smul _ _).symm,
      fun _ => by rw [inv_one,one_smul]; rfl⟩
  | succ m ih =>
    rw [pow_succ,pow_succ]
    refine ⟨mul_ne_zero ih.nz u.nz,by rw [map_mul,ih.fix,u.fix],?_,?_⟩
    · intro i
      change (g^m).val (g.val (E A i)) = _
      rw [u.pos,map_smul,ih.pos,smul_smul,mul_comm]
    intro i
    change (g^m).val (g.val (F A i)) = _
    rw [u.neg,map_smul,ih.neg,smul_smul,mul_inv_rev]

theorem Balanced.centralizes (u : Balanced A g c) (b : Matrix.SpecialLinearGroup (Fin 2) K) :
    Commute g.val (linear A b) := by
  have z : (Subgroup.centralizer {g.val}).comap (linear A) = ⊤ := by
    apply BlockTest.generated
    intro i j ij x
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have r := elementary_step A ij x
    have t := r.conj (Recognition.inside O g.property)
    rw [u.neg,map_smul,u.pos] at t
    have e := t.scale
    rw [map_inv₀,u.fix,smul_comm c⁻¹ x,inv_smul_smul₀ u.nz] at e
    exact (mul_inv_eq_iff_eq_mul.mp (LinearEquiv.ext (fun y => (e y).trans (r y).symm))).symm
  have m : linear A b ∈ Subgroup.centralizer {g.val} :=
    (show b ∈ (Subgroup.centralizer {g.val}).comap (linear A) by rw [z]; trivial)
  exact (Subgroup.mem_centralizer_singleton_iff.mp m).symm

theorem Balanced.collapse [Finite K] [Finite V] (u : Balanced A g c)
    (large : 4 < Nat.card K) (z : g ∈ center (Recognition.Derived O)) : c^2 = 1 := by
  obtain ⟨a,f,t⟩ := nontrivial_fixed (O := O) (fixed_room O large)
  have s : HasShort (Recognition.Derived O) O (E A 0) (E A 1) :=
    short (planePair A 0) f t (singE _ _) (EE _ _ _)
      (show O.B (F A 0) (E A 1) = 0 by rw [FE,if_neg (by decide)])
  obtain ⟨r,m,h⟩ := s
  have e : r (F A 0) = F A 0 + (-O.s.η) • E A 1 := by
    rw [h,Recognition.step,EF,if_pos rfl,EF,if_neg (by decide),mul_zero,zero_smul,add_zero]
  have eq : r (g.val (F A 0)) = g.val (r (F A 0)) :=
    congrArg (fun k : Recognition.Derived O => k.val (F A 0))
      (Subgroup.mem_center_iff.mp z ⟨r,m⟩)
  rw [u.neg,map_smul,e,smul_add,map_add,u.neg,map_smul,u.pos] at eq
  have k := add_left_cancel eq
  rw [smul_smul,smul_smul,mul_comm c⁻¹] at k
  have n := mul_left_cancel₀ (neg_ne_zero.mpr (eta_ne O)) (smul_left_injective K (nzE A 1) k)
  rw [sq]
  exact (congrArg (c * ·) n.symm).trans (mul_inv_cancel₀ u.nz)

end QIso.Supplement.SmallRank
