import Supplement.RankThree.Turn

/-!
# A scalar from three short roots

The rotation supplies short roots with parameters e, f and e+f.
Their product detects the cross term even in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

theorem scalar (q : Nat.card K = 2) (l : ContainsLinear C H)
    (m : g ∈ H) (u : g ∈ fullGroup O) (p : g (E C 0) = E C 0)
    (i : g (E C 2) = E C 2 + F C 2) (j : g (F C 2) = E C 2) :
    E C 2 ∈ growth H (singE C 0) ∧
      ∀ t, PolarPair.Admits O t → HasLong H O (E C 0) t := by
  have ne : (0 : Fin 3) ≠ 2 := by decide
  have r := l.positive ne
  have s := r.conj m u
  rw [p,j] at s
  refine ⟨s.grows _ (EE _ _ _),fun t _ => ?_⟩
  by_cases h : t = 0
  · subst t
    exact ⟨1,H.one_mem,zero_long _ _⟩
  have k := s.conj m u
  rw [p,i] at k
  have a := r 1
  have b := s 1
  have c := k 1
  rw [one_smul] at a b c
  obtain ⟨A,d,x⟩ := a
  obtain ⟨B,e,y⟩ := b
  obtain ⟨L,w,z⟩ := c
  have f : O.B (E C 0) (F C 2) = 0 := by rw [EF,if_neg ne]
  have v := y.slide.mul x.slide (singE C 0) (EE C _ _) f
  have a := v.difference z.slide (singE C 0) (by rw [O.B.add,EE,f,zero_add])
  rw [EF,if_pos rfl,mul_neg,PolarPair.cancel,zero_add,zero_add,sub_zero] at a
  rw [binary_one q h]
  rw [binary_one q (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))] at a
  exact ⟨_,H.mul_mem (H.mul_mem e d) (H.inv_mem w),a⟩

theorem binary_pair [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]
    (C : Chart O 3) (d : finrank K V = 6) (q : Nat.card K = 2) (f : Flat O)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨g,m,r,t,i,j⟩ := turn C d q f
  obtain ⟨x,y,u⟩ := binary q r m t
  apply FixedPair.pair_of_two
  apply SmallRank.generates (Or.inl (by omega)) e [x,y]
  intro H _ b
  obtain ⟨l,n⟩ := u H (b x List.mem_cons_self) (b y (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨h,a⟩ := scalar q l n (inside O m) (r 0 (by decide)).1 i j
  apply ready (i := 2) (k := 2) l (complete d l (by decide : (0 : Fin 3) ≠ 2) h a) n
  rw [i,O.B.add,EE,zero_add,EF,if_pos rfl]
  exact neg_ne_zero.mpr (eta_ne O)

end QIso.Supplement.RankThree
