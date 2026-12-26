import Supplement.FixedPair.Tilt
import Supplement.FixedPair.Normalizer

/-!
# Recovering the two root lengths on a split four-space

The tilted long root fixes the first plane. Its action on the
second plane gives both a second short direction in the growth
space and a nonzero long coefficient at the second pivot.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}
open Recognition Trim
variable {c b d : K}

open Module

theorem solid [Finite K] (C : Chart O 2) (dim : finrank K V = 4)
    (sub : H ≤ fullGroup O) (l : ContainsLinear C H)
    (y : E C 1 ∈ growth H (singE C 0))
    (u : ∃ t, Seed O t ∧ HasLong H O (E C 1) t)
    (m : g ∈ H) (z : O.B (E C 1) (g (E C 1)) ≠ 0) : Ready H O := by
  obtain ⟨t,s,k⟩ := u
  obtain ⟨h,r,v,e⟩ := l.send_E 1 0
  have a := k.conj r v
  rw [e] at a
  have d : finrank K C.W = 0 := by have := C.rank; omega
  have f : FullAt H O (E C 0) := by
    refine ⟨nzE _ _,singE _ _,seed_all s (singE _ _) (l.scale_E le_rfl 0) a,?_⟩
    apply perpendicular C
    · intro i
      by_cases b : i = 0
      · subst i
        exact own _ _
      rw [show i = 1 by omega]
      exact y
    · intro i b
      exact (l.positive b).grows _ (by rw [EF,if_neg b])
    intro w
    haveI : Subsingleton C.W := finrank_zero_iff.mp d
    rw [Subsingleton.elim w 0,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨h,r,v,e⟩ := l.send_E 0 1
  have b := f.conj r (sub r)
  rw [e] at b
  exact ⟨_,b,g,m,z⟩

theorem recover [Finite K] (C : Chart O 2) (dim : finrank K V = 4)
    (sub : H ≤ fullGroup O) (l : ContainsLinear C H)
    (x : fixedUnits O.s) (n : c ≠ 0) (k : c*((x.val : K)^2-1) = b) (m : b ≠ 0)
    (s : Singular O (F C 1 + c • E C 1))
    (j : g ∈ H) (u : Long O (F C 1 + c • E C 1) (-b⁻¹) g)
    (f : g (E C 0) = E C 0) : Ready H O := by
  have r : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero m)
  have p : O.B (F C 1 + c • E C 1) (E C 1) = 1 := by
    rw [O.B.add_left,FE,if_pos rfl,O.B.scale_left,EE,mul_zero,add_zero]
  have q : O.B (F C 1 + c • E C 1) (F C 1) ≠ 0 := by
    rw [O.B.add_left,FF,O.B.scale_left,EF,if_pos rfl,zero_add]
    exact mul_ne_zero ((map_ne_zero _).mpr n) (neg_ne_zero.mpr (eta_ne O))
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have i := (l.positive ne).grows (singE C 0) (by rw [EF,if_neg ne])
  refine solid C dim sub l (grows_tilt _ j (sub j) f i u q r n) ?_ j ?_
  · obtain ⟨h,y,v,w⟩ := balance l ne.symm x
    have a := tilt (show O.B (F C 1) (E C 1) = 1 by rw [FE,if_pos rfl])
      (singE C 1) s x.val.ne_zero v w k m u
    exact seed_at sub (singE C 1) (nzE C 1) (H.mul_mem j y) a
      (mul_ne_zero (inv_ne_zero x.val.ne_zero) m) j u r
  rw [u,p,mul_one,O.B.add,EE,zero_add,O.B.scale,O.B.add,EF,if_pos rfl,
    O.B.scale,EE,mul_zero,add_zero]
  exact mul_ne_zero r (neg_ne_zero.mpr (eta_ne O))

theorem with_long [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]
    (C : Chart O 2) (dim : finrank K V = 4) (u : ¬ NoLong O) (r : Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  unfold NoLong at u
  push Not at u
  obtain ⟨d,m,t⟩ := u
  let c := O.s.σ d
  have n : c ≠ 0 := (map_ne_zero _).mpr t
  have h : Recognition.Admissible O c := by
    refine ⟨?_,fun k => by unfold c; rw [m.marked k,map_zero]⟩
    change O.s.σ d = O.s.η * O.s.σ (O.s.σ d)
    rw [O.s.invol,mul_comm,m.equation]
  have s := (admissible_iff (singE C 1) (singF C 1) (by rw [FE,if_pos rfl]) c).mpr h
  obtain ⟨x,f⟩ := square_unit r
  let a := (x.val : K)^2-1
  have k : a ≠ 0 := sub_ne_zero.mpr f
  have p : O.s.σ a = a := by unfold a; rw [map_sub,map_pow,unit_fixed,map_one]
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have v : O.B (E C 0) (F C 1 + c • E C 1) = 0 := by
    rw [O.B.add,EF,if_neg ne,O.B.scale,EE,mul_zero,add_zero]
  have w : O.B (F C 0) (F C 1 + c • E C 1) = 0 := by
    rw [O.B.add,FF,O.B.scale,FE,if_neg ne,mul_zero,add_zero]
  obtain ⟨g,m,l⟩ := SmallRank.long (planePair C 0) (lt_trans (by decide) r) s v w
    (inverse_coefficient h n k p)
  have j : g (E C 0) = E C 0 := by rw [l,O.B.flip_zero v,mul_zero,zero_smul,add_zero]
  have o : g (F C 0) = F C 0 := by rw [l,O.B.flip_zero w,mul_zero,zero_smul,add_zero]
  obtain ⟨y,z,t⟩ := combine r (two r) m j o (l.slide.power s (O.B.zero_right _))
  apply pair_of_two
  apply generates (Or.inl (by omega)) e [y,z]
  intro H i b
  obtain ⟨b,d⟩ := t H (b y List.mem_cons_self) (b z (List.mem_cons_of_mem _ List.mem_cons_self))
  exact recover C dim (i.trans (Recognition.inside O)) b x n rfl (mul_ne_zero n k) s d l j

theorem four [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]
    (C : Chart O 2) (dim : finrank K V = 4) (r : Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases z : NoLong O
  · exact (no_long C (large r) z (lt_trans (by decide) r) dim e).pair
  exact with_long C dim z r e

end QIso.Supplement.FixedPair
