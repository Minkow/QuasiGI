import Supplement.Rotation.TernaryRoot

/-!
# A two-coordinate generator with order prime to the field characteristic

Use a primitive trace unless its square is four. In that case the
field is generated additively by one. Trace one works except in
characteristic three, where the product of opposite shears works.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

variable {g : SpecialLinearGroup N K} {σ : Equiv.Perm N} {f : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)} {a : Kˣ}

def Local (e : i ≠ j) (u : SpecialLinearGroup N K) : Prop :=
  ∀ L : Subgroup (SpecialLinearGroup N K),
    (∀ b, move K e b ∈ L) → (∀ b, move K e.symm b ∈ L) → u ∈ L

theorem local_rot (e : i ≠ j) (b : K) : Local e (rot e.symm b) :=
  fun L x y => L.mul_mem (L.mul_mem (y _) (x _)) (y _)

theorem ternary_shift (w : SL.Signed g σ f) (m : g ∈ H)
    (e : i ≠ j) (z : f i = f j) (u : ternary K e ∈ H) :
    ternary K (σ.injective.ne e) ∈ H := by
  have t := H.mul_mem (H.mul_mem m u) (H.inv_mem m)
  rw [←MulAut.conj_apply,ternary,map_mul,w.move,w.move,z,
    mul_div_cancel_left₀ _ (f j).ne_zero] at t
  exact t

theorem unit_edge (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (r : rot ij (1 : K) ∈ H) (s : rot jk (1 : K) ∈ H) :
    move K ij.symm 4 ∈ H := by
  have seed := H.mul_mem (H.mul_mem r s) r
  rw [braid ij jk ik] at seed
  have h := (H.mul_mem_cancel_right (H.mul_mem (H.mul_mem s r) s)).mp seed
  rw [show (1 : K)*(2-1) = 1 by ring] at h
  have t := H.pow_mem (back ij jk ik s h) 4
  rwa [LinearPair.power,Nat.cast_ofNat] at t

theorem choose [Fintype K]
    (c : σ.IsCycleOn ↑(Finset.univ : Finset N)) (d : ∀ i, i ≠ σ i)
    (w : SL.Signed g σ f) (p : σ i = j) (q : σ j = k) (ik : i ≠ k)
    (eq : f i = f j) (ij : i ≠ j) :
    ∃ u : SpecialLinearGroup N K, Local ij u ∧ u^(Fintype.card K ^ 2) = u ∧
      ∀ H : Subgroup (SpecialLinearGroup N K), g ∈ H → u ∈ H → H = ⊤ := by
  obtain ⟨a,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  by_cases sq : (a : K)^2 = 4
  · subst j k
    by_cases t : (3 : K) = 0
    · refine ⟨ternary K ij,fun L x y => L.mul_mem (y _) (x _),ternary_recover t ij,?_⟩
      intro L m r
      have v := ternary_shift w m ij eq r
      exact SL.finish c d w m i
        (twice ij gen sq (ternary_edge t ij (d _) ik r v))
    have h : (1 : K)^2 ≠ 4 := fun e => t (by linear_combination -e)
    refine ⟨rot ij.symm (1 : K),local_rot ij _,recover _ one_ne_zero h,?_⟩
    intro L m r
    have v := transport w m ij.symm eq.symm 1 r
    exact SL.finish c d w m (σ i)
      (twice (d _) gen sq (unit_edge (d (σ i)).symm ij.symm ik.symm v r))
  exact ⟨_,local_rot ij (a : K),recover _ a.ne_zero sq,fun _ m r =>
    cycle c d w m p q ik eq gen sq ij r⟩

end QIso.Supplement.Rotation
