import Supplement.Pivot.Quarter

/-!
# Two generators for the ternary symplectic four-space

A quarter turn fixes the first hyperbolic plane. Taking the
difference twice on the second plane yields a nonzero multiple
of a basis vector. The turn itself supplies its partner.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Pivot
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y w u v' : V} {t d c : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

open Trim FullDegree
variable [Finite K] [Finite V] {C : Chart O 2}

omit [Finite V] in
theorem from_turn (r : (Nat.card K).Prime) (o : 2 < Nat.card K)
    (d : finrank K V = 4) (m : h ∈ fullGroup O) (b : h ∈ H)
    (a : h (E C 0) = E C 0) (p : h (E C 1) = F C 1) (q : h (F C 1) = - E C 1)
    (l : HasSlide H O (E C 0) ((E C 1 - h (E C 1)) - h (E C 1 - h (E C 1)))) :
    ∀ z, O.B (E C 0) z = 0 → z ∈ growth H (singE C 0) := by
  have s : (E C 1 - h (E C 1)) - h (E C 1 - h (E C 1)) = (-2 : K) • F C 1 := by
    rw [p,map_sub,p,q,neg_smul,two_smul]
    abel
  rw [s] at l
  have v := prime r (singE C 0) (by
    rw [O.B.scale,EF,if_neg (by decide : (0 : Fin 2) ≠ 1),mul_zero]) l
  rw [Submodule.smul_mem_iff _ (neg_ne_zero.mpr (SmallDegree.prime_odd r o))] at v
  have u := grow_move v b m a
  rw [q,Submodule.neg_mem_iff] at u
  apply perpendicular C 0
  · intro i
    by_cases e : i = 0
    · rw [e]
      exact own _ _
    rw [show i = 1 by omega]
    exact u
  · intro i e
    rw [show i = 1 by omega]
    exact v
  intro z
  haveI : Subsingleton C.W := finrank_zero_iff.mp (by
    have := C.rank
    omega : finrank K C.W = 0)
  rw [Subsingleton.elim z 0,map_zero]
  exact Submodule.zero_mem _

theorem ternary {T : Type v} [Group T] [IsSimpleGroup T] (d : finrank K V = 4)
    (r : Flat O) (o : Nat.card K = 3) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ a b : T, Subgroup.closure {a,b} = ⊤ := by
  letI := Fintype.ofFinite K
  have p : (Nat.card K).Prime := by rw [o]; decide
  have s : LowPolar.SplitCase O := Or.inr fun x => by simp [Model.N,(r x).1,(r x).2]
  have hi : PolarRange O := Or.inr ⟨d,s,by omega⟩
  obtain ⟨C⟩ := LowPolar.full_chart s 2 (by omega)
  have k := SmallDegree.all_admit (SmallRank.planePair C 0) r 1
  obtain ⟨h,m,a,b,u,v⟩ := quarter C hi r
  have t : h ^ (Fintype.card K ^ 2) = h := by
    rw [←Nat.card_eq_fintype_card,o,show (3 : ℕ)^2 = 4*2+1 by decide,
      pow_succ,pow_mul,fourth d a b u v,one_pow,one_mul]
  have y := pack hi (singE C 0) m a t k (fun c _ => by
    simpa only [mul_one] using SmallDegree.prime_cast p c)
  obtain ⟨j,n,w⟩ := Simplicity.long hi (singF C 0) k
  have z : O.B (E C 0) (j (E C 0)) ≠ 0 := by
    rw [w,FE,if_pos rfl,one_mul,one_smul,O.B.add,EE,zero_add,EF,if_pos rfl,
      ←one_mul O.s.η,←k.equation,map_one]
    exact neg_ne_zero.mpr one_ne_zero
  have i := inside O m
  have l := (w.slide.commutes i b (map_zero _)).symm.mul_inv_cancel
  apply pair hi (singE C 0) (EE C 0 1) y n z e
  intro H _ f _ g t _ w c
  apply from_turn p (by omega) d i f a u v
  exact twice (singE C 0) (EE C 0 1) w i a i a f c l (Commute.refl _)

end QIso.Supplement.Pivot
