import Supplement.PolarPair.Rotation
import Supplement.Rotation.Choice

/-!
# Separating a linear generator from a unipotent isometry

It suffices for the auxiliary isometry to commute with a local
linear block. In particular it may fix the first two pairs. A single power extracts the linear factor even
over the field of order three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}

theorem first_edge (m : 3 ≤ n) : site m 0 ≠ site m 1 := apart m (by decide)

def Reserved (C : Chart O n) (g : V ≃ₗ[K] V) : Prop :=
  ∀ i : Fin n, i.val < 2 → g (E C i) = E C i ∧ g (F C i) = F C i

theorem Reserved.commutes (a : Reserved C g) (b : g ∈ fullGroup O)
    (m : 3 ≤ n) {A : Matrix.SpecialLinearGroup (Fin n) K}
    (t : Rotation.Local (first_edge m) A) : Commute (linear C A) g := by
  let L := (Subgroup.centralizer {g}).comap (linear C)
  have u (i j : Fin n) (p : i.val < 2) (q : j.val < 2) (ij : i ≠ j) (c : K) :
      BlockTest.move K ij c ∈ L := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact ((elementary_step C ij c).commutes b (a _ q).2 (by rw [map_smul,(a _ p).1])).symm
  exact Subgroup.mem_centralizer_singleton_iff.mp
    (t L (u (site m 0) (site m 1) (by change 0 < 2; decide) (by change 1 < 2; decide) _)
      (u (site m 1) (site m 0) (by change 1 < 2; decide) (by change 0 < 2; decide) _))

theorem start (H : Subgroup (V ≃ₗ[K] V)) (C : Chart O n)
    (t : H.comap (linear C) = ⊤) : ContainsLinear C H := by
  intro g
  change g ∈ H.comap (linear C)
  rw [t]
  trivial

theorem combine_local [Fintype K] (m : 3 ≤ n) (a : ∀ A : Matrix.SpecialLinearGroup (Fin n) K,
    Rotation.Local (first_edge m) A → Commute (linear C A) g) (b : g ∈ Recognition.Derived O)
    (y : g ^ (Fintype.card K ^ 2) = 1) :
    ∃ r s : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V),
      r.val ∈ H → s.val ∈ H → ContainsLinear C H ∧ g ∈ H := by
  have ik : site m 0 ≠ site m 2 := apart m (by decide)
  obtain ⟨A,f,w,e⟩ := Rotation.align K (finRotate n) (first_edge m) ik (apart m (by decide))
  obtain ⟨B,t,p,d⟩ := Rotation.choose (cyclic (by omega : 2 ≤ n)) (away m) w
    (successor m (by decide)) (successor m (by decide)) ik e (first_edge m)
  refine ⟨⟨_,linear_mem C m A⟩,⟨_,(Recognition.Derived O).mul_mem (linear_mem C m B) b⟩,?_⟩
  intro H r s
  change linear C B * g ∈ H at s
  have x := H.pow_mem s (Fintype.card K ^ 2)
  rw [(a _ t).mul_pow,y,mul_one,←map_pow,p] at x
  exact ⟨start H C (d (H.comap (linear C)) r x),(H.mul_mem_cancel_left x).mp s⟩

theorem combine [Fintype K] (m : 3 ≤ n) (a : Reserved C g) (b : g ∈ Recognition.Derived O)
    (y : g ^ (Fintype.card K ^ 2) = 1) :
    ∃ r s : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V),
      r.val ∈ H → s.val ∈ H → ContainsLinear C H ∧ g ∈ H := by
  exact combine_local m (fun _ t => a.commutes (inside O b) m t) b y

end QIso.Supplement.PolarPair
