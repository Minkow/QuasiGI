import Supplement.PolarPair.Criterion
import Supplement.SmallRank.Count

/-!
# Generation before taking a small simple image

At one point we need every translation and an element carrying
the point to a nonorthogonal point. Conjugation then supplies all
the translations at all singular lines. One of them moves the
opposite point, so the normal image cannot be trivial.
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

open Recognition
variable {H : Subgroup (V ≃ₗ[K] V)} {x y w : V} {g : V ≃ₗ[K] V}

def Ready (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) : Prop :=
  ∃ x, FullAt H O x ∧ ∃ g ∈ H, O.B x (g x) ≠ 0

def Room (O : Model K V) : Prop :=
  3 ≤ finrank K V ∨ ∃ d : K, d ≠ 0 ∧ PolarPair.Admits O d

theorem parameter [Finite V] (r : 3 ≤ finrank K V) (x : V) (O : Model K V) :
    ∃ w, O.B x w = 0 ∧ w ∉ (K ∙ x : Submodule K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let f := O.B.right x
  have n : ¬ LinearMap.ker f ≤ (K ∙ x : Submodule K V) := by
    intro h
    have a := (Submodule.finrank_mono h).trans (size_line K x)
    have b := f.finrank_range_add_finrank_ker
    have e := (Submodule.finrank_le (LinearMap.range f)).trans_eq (finrank_self K)
    omega
  exact Set.not_subset.mp n

theorem moving [Finite V] (r : Room O) (a : FullAt H O x) (p : O.B x y ≠ 0) :
    ∃ f ∈ H, Simplicity.At O x f ∧ f y ≠ y := by
  rcases r with r|⟨d,n,m⟩
  · obtain ⟨w,h,k⟩ := parameter r x O
    obtain ⟨f,t,c,s⟩ := available (a.all _ h)
    refine ⟨f,t,⟨w,c,h,s⟩,fun e => k ?_⟩
    have q := s.offset (U := K ∙ x) (mem_span_singleton_self _) y
    rw [e,sub_self,zero_sub,Submodule.neg_mem_iff] at q
    simpa only [inv_smul_smul₀ p] using (K ∙ x : Submodule K V).smul_mem (O.B x y)⁻¹ q
  obtain ⟨f,t,s⟩ := a.long d m
  refine ⟨f,t,⟨0,d,O.B.zero_right _,s.slide⟩,?_⟩
  rw [s,ne_eq,add_eq_left]
  exact smul_ne_zero (mul_ne_zero n p) a.nz

def roots (O : Model K V) := (Simplicity.elementary O).comap (Recognition.Derived O).subtype

theorem normal (O : Model K V) : (roots O).Normal := by
  let f := Subgroup.inclusion (inside O)
  exact (Simplicity.normal_elementary O).comap f

theorem reaches [Finite V] (a : Ready H O) (r : Room O) (h : H ≤ Recognition.Derived O) :
    Simplicity.elementary O ≤ H ∧ ¬ roots O ≤ center (Recognition.Derived O) := by
  obtain ⟨x,v,g,m,p⟩ := a
  have s := h.trans (inside O)
  constructor
  · apply (Subgroup.closure_le _).mpr
    rintro t ⟨i,y,n,b,u⟩
    obtain ⟨c,nc,j⟩ := everywhere v (v.conj m (s m)) s p n b
    exact j.contains s (inside O i) (Simplicity.At.rescale (inv_ne_zero nc)
      (by rwa [inv_smul_smul₀ nc]))
  obtain ⟨f,t,u,k⟩ := moving r v p
  intro z
  let b : Recognition.Derived O := ⟨f,h t⟩
  have n : b ∈ roots O := Subgroup.subset_closure
    (show f ∈ Simplicity.generators O from ⟨h t,x,v.nz,v.sing,u⟩)
  have e : g (f x) = f (g x) := congrArg (fun j : Recognition.Derived O => j.val x)
    (Subgroup.mem_center_iff.mp (z n) ⟨g,h m⟩)
  exact k (e.symm.trans (congrArg g (u.fixes v.sing)))

theorem cover [Finite V] [IsSimpleGroup T] (r : Room O)
    (e : T ≃* Projectivization (fullGroup O)) (P : Subgroup T)
    (u : Ready ((P.comap (e.symm.toMonoidHom.comp
      (QuotientGroup.mk' (center (Recognition.Derived O))))).map (Recognition.Derived O).subtype) O) :
    P = ⊤ := by
  let D := Recognition.Derived O
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' (center D))
  have onto : Function.Surjective π := e.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  let J := P.comap π
  let H := J.map D.subtype
  have s : H ≤ D := map_subtype_le _
  obtain ⟨k,n⟩ := reaches (H := H) u r s
  have b : (roots O).map π ≤ P := by
    apply Subgroup.map_le_iff_le_comap.mpr
    intro g m
    exact (Subgroup.mem_map_iff_mem D.subtype_injective).mp (k m)
  apply top_unique
  have j := (normal O).map π onto
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ j with z|z
  · apply False.elim
    apply n
    intro g m
    have h : π g = 1 := MonoidHom.mem_ker.mp ((Subgroup.map_eq_bot_iff _).mp z m)
    apply (QuotientGroup.eq_one_iff _).mp
    exact e.symm.injective (h.trans (map_one _).symm)
  rwa [z] at b

theorem generates [Finite V] [IsSimpleGroup T] (r : Room O)
    (e : T ≃* Projectivization (fullGroup O)) (L : List (Recognition.Derived O))
    (u : ∀ H : Subgroup (V ≃ₗ[K] V), H ≤ Recognition.Derived O →
      (∀ g ∈ L, g.val ∈ H) → Ready H O) :
    Generated T L.length := by
  let D := Recognition.Derived O
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' (center D))
  let P := Short.groupOf (L.map π)
  refine ⟨L.map π,by rw [List.length_map],cover r e P ?_⟩
  apply u _ (map_subtype_le _)
  intro g m
  exact ⟨g,Subgroup.subset_closure (show π g ∈ {x | x ∈ L.map π} from List.mem_map_of_mem m),rfl⟩

end QIso.Supplement.SmallRank
