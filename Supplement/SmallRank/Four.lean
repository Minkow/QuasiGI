import Supplement.SmallRank.Swap

/-!
# Five generators on two split hyperbolic pairs

Use a linear block and its conjugate by an exchange. The fifth
generator is a single long root, allowed to be the identity.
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

open Recognition Trim
variable {i j k : Fin n} {H : Subgroup (V ≃ₗ[K] V)}
  {x w : V} {g : V ≃ₗ[K] V} {a : K}

variable [Finite V] [Finite K]

omit [Finite V] [Finite K] in
theorem complete (l : ContainsLinear C H) (p : Packet.Edges C H)
    (size : 2 ≤ n) (w : finrank K C.W = 0) (ne : i ≠ j)
    {d : K} (s : Seed O d) (u : HasLong H O (E C j) d) : Ready H O := by
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  letI : Subsingleton C.W := finrank_zero_iff.mp w
  have f : FullAt H O (E C j) := by
    refine ⟨nzE _ _,singE _ _,seed_all s (singE _ _) (l.scale_E size j) u,?_⟩
    apply perpendicular C
    · intro k
      by_cases e : j = k
      · subst k
        exact own _ _
      exact (p.1 e).grows _ (EE _ _ _)
    · intro k h
      exact (l.positive h).grows _ (by rw [EF,if_neg h])
    intro b
    rw [Subsingleton.elim b 0,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨g,m,t⟩ := p.opposite ne l
  refine ⟨_,f,g,m,?_⟩
  rw [t,EF,if_pos rfl]
  exact neg_ne_zero.mpr (eta_ne O)

theorem four [IsSimpleGroup T]
    (C : Chart O 2) (dim : finrank K V = 4) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : Generated T 5 := by
  let P := planePair C 1
  have ne : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨d,s⟩ := seed O
  obtain ⟨g,k,u⟩ := SmallRank.long P (fixed_room O large) (singE C 0) (EE C 1 0)
    (show O.B (F C 1) (E C 0) = 0 by rw [FE,if_neg ne]) s.good
  obtain ⟨a,b,p⟩ := SL.pair (K := K) (N := Fin 2)
  let z : fullGroup O := ⟨swap P,LowPolar.swap_mem P⟩
  let f (x : _root_.Matrix.SpecialLinearGroup (Fin 2) K) : Recognition.Derived O :=
    ⟨_,Simplicity.normal_derived z (LowPolar.image C (by omega : 3 < Nat.card K) x)⟩
  apply with_linear C (by decide) large e [f a,f b,⟨g,k⟩]
  intro H _ l m
  have t : Subgroup.closure {a,b} ≤ (swapGroup P H).comap (linear C) := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|rfl)
    · exact m (f _) List.mem_cons_self
    exact m (f _) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [p] at t
  have r : ContainsLinear C (swapGroup P H) := fun x => t (Subgroup.mem_top x)
  exact complete l (around l ne r) le_rfl (by have := C.rank; omega) ne s
    ⟨_,m _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),u⟩

end QIso.Supplement.SmallRank
