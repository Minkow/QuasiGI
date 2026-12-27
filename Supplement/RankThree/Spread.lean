import Supplement.FixedPair.Second

/-!
# Spreading one additional translation direction

The linear group propagates a single positive direction to the
whole perpendicular hyperplane. To move the pivot it suffices
that one positive vector acquire a nonzero negative component.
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

theorem directions (l : ContainsLinear C H) (ji : j ≠ i)
    (x : E C i ∈ growth H (singE C j)) (k : Fin 3) :
    E C k ∈ growth H (singE C j) := by
  by_cases e : k = i
  · exact e.symm ▸ x
  have y := grow_move x (l (BlockTest.move K e 1)) (linear_iso C _)
    (elementary_fixed_E e 1 ji.symm)
  rw [elementary_E,one_smul] at y
  have u := (growth H (singE C j)).sub_mem y x
  rwa [add_sub_cancel_left] at u

theorem complete (d : finrank K V = 6) (l : ContainsLinear C H) (ji : j ≠ i)
    (x : E C i ∈ growth H (singE C j))
    (u : ∀ t, PolarPair.Admits O t → HasLong H O (E C j) t) :
    FullAt H O (E C j) := by
  refine ⟨nzE _ _,singE _ _,u,?_⟩
  apply perpendicular C _ (directions l ji x)
  · intro k e
    exact (l.positive e).grows _ (by rw [EF,if_neg e])
  intro w
  haveI : Subsingleton C.W := finrank_zero_iff.mp (by
    have := C.rank
    omega : finrank K C.W = 0)
  rw [Subsingleton.elim w 0,map_zero]
  exact Submodule.zero_mem _

theorem ready (l : ContainsLinear C H) (w : FullAt H O (E C j)) (m : g ∈ H)
    (b : O.B (E C i) (g (E C k)) ≠ 0) : SmallRank.Ready H O := by
  obtain ⟨a,h,u,e⟩ := l.send_E j i
  obtain ⟨f,n,_,r⟩ := l.send_E i k
  have x := w.conj h u
  rw [e] at x
  exact ⟨_,x,_,H.mul_mem m n,by rw [LinearEquiv.mul_apply,r]; exact b⟩

theorem regular (d : finrank K V = 6) (l : ContainsLinear C H) (ji : j ≠ i)
    (x : E C i ∈ growth H (singE C j)) (r : ¬ Flat O ∨ (2 : K) ≠ 0) :
    FullAt H O (E C j) :=
  complete d l ji x (fun _ e => Packet.central_if ji l x r e)

end QIso.Supplement.RankThree
