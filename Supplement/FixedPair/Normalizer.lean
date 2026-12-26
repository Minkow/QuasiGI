import Supplement.FixedPair.Commuting

/-!
# The normalizer of the linear block

If there are no nonzero long coefficients, the two other root
groups centralize the linear block. In a simple central quotient
this already forces the projection of the block to be onto.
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

open Module Recognition Trim Subgroup
variable {c b d : K} {u v w : V} {f : V ≃ₗ[K] V}
  {T : Type v} [Group T]

theorem normalizes {A : Subgroup T} {x : T} (h : ∀ y ∈ A, y*x = x*y) :
    x ∈ A.normalizer := by
  intro y
  constructor
  · intro j
    rwa [←h y j,mul_inv_cancel_right]
  intro j
  have k := h _ j
  rw [inv_mul_cancel_right] at k
  have p : x*y*x⁻¹ = y := mul_left_cancel k.symm
  rwa [p] at j

variable [Finite K] [Finite V] (C : Chart O 2) (q : 3 < Nat.card K)

def stabilizer (C : Chart O 2) (q : 3 < Nat.card K) :=
  (((project C q).range.normalizer).comap
    (QuotientGroup.mk' (center (Recognition.Derived O)))).map (Recognition.Derived O).subtype

omit [Finite V] in
theorem linear_stable : ContainsLinear C (stabilizer C q) :=
  fun A => ⟨block C q A,Subgroup.le_normalizer (show project C q A ∈ (project C q).range
    from ⟨A,rfl⟩),rfl⟩

omit [Finite V] in
theorem stable (z : NoLong O) {i j : Fin 2} (h : i ≠ j)
    (m : f ∈ Recognition.Derived O)
    (b : PolarPair.Short O (E C i) (c • E C j) f ∨
      PolarPair.Short O (F C i) (c • F C j) f) :
    f ∈ stabilizer C q := by
  let π := QuotientGroup.mk' (center (Recognition.Derived O))
  let x : Recognition.Derived O := ⟨f,m⟩
  refine ⟨x,normalizes (A := (project C q).range) (x := π x) ?_,rfl⟩
  rintro y ⟨A,rfl⟩
  change π (block C q A) * π x = π x * π (block C q A)
  rw [←map_mul,←map_mul]
  exact congrArg π (Subtype.ext (commutes C z h b (Recognition.inside O m) A))

theorem edges (z : NoLong O) (r : 1 < Nat.card (fixedUnits O.s)) :
    Packet.Edges C (stabilizer C q) := by
  obtain ⟨x,a,n⟩ := nontrivial_fixed r
  constructor
  · intro i j h c
    obtain ⟨g,m,b⟩ := SmallRank.short (planePair C i) a n ((singE C j).scale c)
      (by change O.B (E C i) _ = 0; rw [O.B.scale,EE,mul_zero])
      (by change O.B (F C i) _ = 0; rw [O.B.scale,FE,if_neg h,mul_zero])
    exact ⟨_,stable C q z h m (Or.inl b),b⟩
  intro i j h c
  obtain ⟨g,m,b⟩ := SmallRank.short (SmallRank.reverse (planePair C i)) a n ((singF C j).scale c)
    (by change O.B (F C i) _ = 0; rw [O.B.scale,FF,mul_zero])
    (by
      change O.B (-O.s.η • E C i) _ = 0
      rw [O.B.scale,O.B.scale_left,EF,if_neg h,mul_zero,mul_zero])
  exact ⟨_,stable C q z h m (Or.inr b),b⟩

include C q in
theorem no_long [IsSimpleGroup T] (z : NoLong O) (r : 1 < Nat.card (fixedUnits O.s))
    (dim : finrank K V = 4) (e : T ≃* Projectivization (fullGroup O)) :
    SLImage T := by
  let P := Projectivization (fullGroup O)
  letI : IsSimpleGroup P := e.symm.isSimpleGroup
  let f := project C q
  have s : Seed O 0 := ⟨admissible_zero _,fun t h => ⟨0,0,0,by simp [z _ h]⟩⟩
  have a : f.range.normalizer = ⊤ := by
    refine SmallRank.cover (O := O) (Or.inl (by omega)) (MulEquiv.refl P) f.range.normalizer ?_
    change Ready (stabilizer C q) O
    have ne : (0 : Fin 2) ≠ 1 := by decide
    have l := linear_stable C q
    have p := edges C q z r
    obtain ⟨g,m,t⟩ := p.opposite ne l
    refine solid C dim ((map_subtype_le _).trans (Recognition.inside O)) l
      ((p.1 ne).grows _ (EE _ _ _)) ⟨0,s,_,(stabilizer C q).one_mem,zero_long _ _⟩ m ?_
    rw [t,EF,if_pos rfl]
    exact neg_ne_zero.mpr (eta_ne O)
  have onto : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (normalizer_eq_top_iff.mp a) with h | h
    · have eq := MonoidHom.range_eq_bot_iff.mp h
      apply False.elim
      apply detected C q le_rfl
      change f.ker = ⊤
      rw [eq]
      exact top_unique fun _ _ => MonoidHom.mem_ker.mpr rfl
    exact h
  exact ⟨K,inferInstance,inferInstance,2,e.symm.toMonoidHom.comp f,e.symm.surjective.comp onto⟩

end QIso.Supplement.FixedPair
