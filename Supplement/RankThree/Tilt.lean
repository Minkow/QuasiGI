import Supplement.RankThree.Spread

/-!
# A long root in the third hyperbolic plane

The root line has both coordinates nonzero. Acting on the second
endpoint in that plane adds the missing translation direction.
Acting on the first endpoint takes it outside its perpendicular
hyperplane.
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

theorem away {j : Fin 3} (p : j.val < 2)
    (l : Long O (F C 2 + a • E C 2) b g) : g (E C j) = E C j ∧ g (F C j) = F C j := by
  have n : (2 : Fin 3) ≠ j := by omega
  constructor
  · rw [l,O.B.add_left,FE,if_neg n,O.B.scale_left,EE,mul_zero,zero_add,
      mul_zero,zero_smul,add_zero]
  rw [l,O.B.add_left,FF,O.B.scale_left,EF,if_neg n,mul_zero,zero_add,
    mul_zero,zero_smul,add_zero]

theorem recover (d : finrank K V = 6) (l : ContainsLinear C H)
    (r : ¬ Flat O ∨ (2 : K) ≠ 0) (m : g ∈ H) (u : g ∈ fullGroup O)
    (n : a ≠ 0) (k : b ≠ 0) (y : Long O (F C 2 + a • E C 2) b g) :
    SmallRank.Ready H O := by
  have ne : (0 : Fin 3) ≠ 2 := by decide
  have z := (l.positive ne).grows (singE C 0) (by rw [EF,if_neg ne])
  have p : O.B (F C 2 + a • E C 2) (F C 2) ≠ 0 := by
    rw [O.B.add_left,FF,O.B.scale_left,EF,if_pos rfl,zero_add]
    exact mul_ne_zero ((map_ne_zero _).mpr n) (neg_ne_zero.mpr (eta_ne O))
  have w := FixedPair.grows_tilt (singE C 0) m u (away (j := 0) (by decide) y).1 z y p k n
  apply ready (i := 2) (k := 2) l (regular d l ne w r) m
  rw [y,O.B.add_left,FE,if_pos rfl,O.B.scale_left,EE,mul_zero,add_zero,mul_one,
    O.B.add,EE,zero_add,O.B.scale,O.B.add,EF,if_pos rfl,O.B.scale,EE,mul_zero,add_zero]
  exact mul_ne_zero k (neg_ne_zero.mpr (eta_ne O))

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

theorem with_long (C : Chart O 3) (d : finrank K V = 6) (u : ¬ FixedPair.NoLong O)
    (r : ¬ Flat O ∨ (2 : K) ≠ 0) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  letI := Fintype.ofFinite K
  unfold FixedPair.NoLong at u
  push Not at u
  obtain ⟨b,m,k⟩ := u
  let a := O.s.σ b
  have n : a ≠ 0 := (map_ne_zero _).mpr k
  have h : Recognition.Admissible O a := by
    refine ⟨?_,fun z => by unfold a; rw [m.marked z,map_zero]⟩
    change O.s.σ b = O.s.η * O.s.σ (O.s.σ b)
    rw [O.s.invol,mul_comm,m.equation]
  have s := (admissible_iff (singE C 2) (singF C 2) (by rw [FE,if_pos rfl]) a).mpr h
  obtain ⟨g,m,l⟩ := Simplicity.long (.inl (by omega)) s m
  have z : Reserved C g := fun _ p => away p l
  obtain ⟨x,y,t⟩ := PolarPair.combine le_rfl z m (l.slide.power s (O.B.zero_right _))
  apply FixedPair.pair_of_two
  apply SmallRank.generates (Or.inl (by omega)) e [x,y]
  intro H _ b
  obtain ⟨w,f⟩ := t H (b x List.mem_cons_self) (b y (List.mem_cons_of_mem _ List.mem_cons_self))
  exact recover d w r f (inside O m) n k l

end QIso.Supplement.RankThree
