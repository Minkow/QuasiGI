import Supplement.ProjectiveLine.Chart
import Supplement.Primitive.Degree
import Supplement.RankOne.Long

/-!
# Small fields in dimension two

If the allowed set of lines spans the plane, the kernel of
the action on it is diagonal in a basis, hence abelian. A
nonabelian simple central quotient therefore requires five
allowed lines. For polar groups only the fixed field matters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

theorem width_bound [Finite K] (O : Model K V) :
    width O ≤ Nat.card (fixedUnits O.s) + 1 := by
  by_cases h : ∃ d : Parameters O, d.val ≠ 0
  · obtain ⟨d,n⟩ := h
    let f (t : Parameters O) : {x : K // O.s.σ x = x} :=
      ⟨O.s.σ t.val / O.s.σ d.val,ratio (to_long d.property) (to_long t.property)⟩
    have i : Function.Injective f := by
      intro t u e
      apply Subtype.ext
      apply O.s.σ.injective
      exact (div_left_inj' ((map_ne_zero _).mpr n)).mp (congrArg Subtype.val e)
    exact (Nat.card_le_card_of_injective f i).trans (from_fixed O.s)
  push_neg at h
  haveI : Subsingleton (Parameters O) := ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
  haveI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  rw [width,Nat.card_unique]
  exact Nat.succ_pos _

variable [Finite V] {S : V → Prop} {J : Subgroup (V ≃ₗ[K] V)}
  {x : V}

omit [Finite V] in
theorem diagonal (u : Recognition.Admits J S) (p : S x) (n : x ≠ 0)
    (g : u.action.ker) : ∃ a : K, a • x = g.val.val x := by
  let X := Point.ofVec K n p
  have e : u.send g.val X = X :=
    Equiv.congr_fun (MonoidHom.mem_ker.mp g.property) X
  have m := u.carries g.val X (Point.ofVec_mem K n p)
  change g.val.val x ∈ (u.send g.val X).line at m
  rw [e] at m
  exact mem_span_singleton.mp m

theorem kernel (dim : finrank K V = 2) (C : ProjectiveLine.Chart K V)
    (u : Recognition.Admits J S) (p : S C.x) (q : S C.y) :
    IsSolvable u.action.ker := by
  apply isSolvable_of_comm
  intro g f
  have comm (x : V) (s : S x) (n : x ≠ 0) :
      g.val.val (f.val.val x) = f.val.val (g.val.val x) := by
    obtain ⟨a,b⟩ := diagonal u s n g
    obtain ⟨c,d⟩ := diagonal u s n f
    rw [←b,←d,map_smul,map_smul,←b,←d,smul_comm]
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
  obtain ⟨a,b,rfl⟩ := C.expand dim x
  change g.val.val (f.val.val _) = f.val.val (g.val.val _)
  simp only [map_add,map_smul,comm _ p C.nz,comm _ q C.apart.nz]

omit [Finite V] in
theorem perm {X : Type v} [Finite X] (b : Nat.card X ≤ 4) : IsSolvable (Equiv.Perm X) := by
  letI := Primitive.small_soluble b
  exact solvable_of_solvable_injective (f := (Finite.equivFin X).permCongrHom.toMonoidHom)
    (Finite.equivFin X).permCongrHom.injective

omit [Finite V] in
theorem derived_nonsolvable [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (na : Diagonal.Nonabelian T) : ¬ IsSolvable (QIso.Supplement.Derived J) := by
  intro h
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' (center (QIso.Supplement.Derived J)))
  have t : IsSolvable T := solvable_of_surjective (f := π)
    (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))
  obtain ⟨x,y,k⟩ := na
  exact k (IsSimpleGroup.comm_iff_isSolvable.mpr t x y)

omit [Finite V] in
theorem nonsolvable [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (na : Diagonal.Nonabelian T) : ¬ IsSolvable J :=
  fun _ => derived_nonsolvable e na (solvable_of_solvable_injective
    (Subgroup.inclusion_injective (commutator_le_self J)))

theorem enough [IsSimpleGroup T] (dim : finrank K V = 2) (C : ProjectiveLine.Chart K V)
    (u : Recognition.Admits J S) (p : S C.x) (q : S C.y)
    (e : T ≃* Projectivization J) (na : Diagonal.Nonabelian T) :
    5 ≤ Nat.card (Point K S) := by
  by_contra! b
  letI := perm (show Nat.card (Point K S) ≤ 4 by omega)
  letI := kernel dim C u p q
  letI l : IsSolvable J := by
    apply solvable_of_ker_le_range u.action.ker.subtype u.action
    rw [Subgroup.range_subtype]
  exact nonsolvable e na l

theorem slopes {A : Type v} [Finite A] (dim : finrank K V = 2)
    (C : ProjectiveLine.Chart K V) (p : S C.x)
    (b : ∀ x, S x → ∀ t : K, S (t • x))
    (f : A → K) (v : ∀ a, S (f a • C.x + C.y))
    (u : ∀ c : K, S (c • C.x + C.y) → ∃ a, f a = c) :
    Nat.card (Point K S) ≤ Nat.card A + 1 := by
  let g : Option A → Point K S
    | none => Point.ofVec K C.nz p
    | some a => Point.ofVec K (C.nonzero (f a)) (v a)
  suffices Function.Surjective g by
    have h := Nat.card_le_card_of_surjective g this
    letI := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card (α := Option A),Fintype.card_option] at h
    rwa [Nat.card_eq_fintype_card (α := A)]
  intro X
  obtain ⟨a,c,h⟩ := C.expand dim X.vec
  by_cases t : c = 0
  · rw [t,zero_smul,add_zero] at h
    exact ⟨none,(g none).same X X.nz (mem_span_singleton.mpr ⟨a,h⟩) X.mem⟩
  have w := b X.vec X.good c⁻¹
  rw [←h,smul_add,smul_smul,inv_smul_smul₀ t] at w
  obtain ⟨z,e⟩ := u _ w
  refine ⟨some z,(g (some z)).same X (C.nonzero (f z)) (Point.ofVec_mem K _ _) ?_⟩
  have j := X.line.smul_mem c⁻¹ X.mem
  rwa [←h,smul_add,smul_smul,inv_smul_smul₀ t,←e] at j

theorem two_space [Finite K] (dim : finrank K V = 2) (q : Nat.card K ≤ 3) :
    IsSolvable (V ≃ₗ[K] V) := by
  obtain ⟨x,a⟩ := Recognition.outside (U := (⊥ : Submodule K V)) (by rw [finrank_bot,dim]; decide)
  have n : x ≠ 0 := fun t => a (by rw [t]; exact Submodule.zero_mem _)
  obtain ⟨y,m⟩ := Recognition.outside (U := K ∙ x) (by rw [finrank_span_singleton n,dim]; decide)
  let C : ProjectiveLine.Chart K V := ⟨x,y,n,m⟩
  let S : V → Prop := fun _ => True
  let J : Subgroup (V ≃ₗ[K] V) := ⊤
  have r : Recognition.Admits J S := fun _ _ _ => trivial
  have b := slopes (S := S) dim C trivial (fun _ _ _ => trivial)
    (id : K → K) (fun _ => trivial) (fun a _ => ⟨a,rfl⟩)
  letI := perm (show Nat.card (Point K S) ≤ 4 by omega)
  letI := kernel dim C r trivial trivial
  letI : IsSolvable J := by
    apply solvable_of_ker_le_range r.action.ker.subtype r.action
    rw [Subgroup.range_subtype]
  exact solvable_of_surjective (f := J.subtype) (fun f => ⟨⟨f,trivial⟩,rfl⟩)

variable [IsSimpleGroup T] [Finite K]

theorem linear_size (dim : finrank K V = 2)
    (e : T ≃* Projectivization J) (na : Diagonal.Nonabelian T) :
    3 < Nat.card K := by
  by_contra! q
  letI := two_space dim q
  exact nonsolvable e na inferInstance

theorem polar_size (P : Pair O) (dim : finrank K V = 2)
    (e : T ≃* Projectivization (fullGroup O)) (na : Diagonal.Nonabelian T) :
    FixedPair.Enough O.s := by
  have n : Realization.Apart K P.u P.v := by
    intro z
    obtain ⟨c,h⟩ := mem_span_singleton.mp z
    have b := P.vu
    rw [←h,O.B.scale_left,P.uu,mul_zero] at b
    exact zero_ne_one b
  let C : ProjectiveLine.Chart K V := ⟨P.u,P.v,(pair_nz P).1,n⟩
  have r : Recognition.Admits (fullGroup O) (Singular O) := fun a _ t => t.image a.property
  have s : Singular O C.x := ⟨P.uu,P.qu⟩
  have t : Singular O C.y := ⟨P.vv,P.qv⟩
  have h := enough dim C r s t e na
  have f (a : K) : Singular O (a • C.x + C.y) ↔ Recognition.Admissible O a := by
    rw [add_comm]
    exact admissible_iff s t P.vu _
  have b := slopes dim C s (fun _ z c => z.scale c) (Subtype.val : Parameters O → K)
    (fun a => (f _).mpr a.property) (fun a z => ⟨⟨a,(f _).mp z⟩,rfl⟩)
  have k : 5 ≤ width O + 1 := h.trans b
  have u := width_bound O
  unfold FixedPair.Enough
  omega

end QIso.Supplement.RankOne
