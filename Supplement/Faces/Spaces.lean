import Supplement.Recognition.Closure
import Supplement.Faces.Neighbor

/-!
# Transport of totally singular spaces

Keep the acting group before projectivization. Every scalar in
the kernel of the projective action preserves every subspace.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

abbrev push (g : Derived O) (U : Submodule K V) := U.map g.val.toLinearMap
variable {g f : Derived O}

theorem mem_push : x ∈ push g U ↔ g.val.symm x ∈ U := by
  constructor
  · rintro ⟨y,m,rfl⟩
    simpa using m
  intro h
  exact ⟨_,h,g.val.apply_symm_apply _⟩

theorem pushed (g : Derived O) (m : x ∈ U) : g.val x ∈ push g U := ⟨x,m,rfl⟩

theorem push_le (g : Derived O) (b : ∀ x ∈ U, g.val x ∈ L) : push g U ≤ L := by
  rintro _ ⟨x,h,rfl⟩
  exact b x h

theorem push_mul (g f : Derived O) (U : Submodule K V) :
    push (g*f) U = push g (push f U) := by
  ext x
  rw [mem_push,mem_push,mem_push]
  rfl

theorem push_one (O : Model K V) (U : Submodule K V) :
    push (1 : Derived O) U = U := by ext; exact mem_push

theorem push_inv (g : Derived O) (U : Submodule K V) : push g⁻¹ (push g U) = U := by
  rw [←push_mul,inv_mul_cancel,push_one]

theorem dim (g : Derived O) (U : Submodule K V) :
    finrank K (push g U) = finrank K U := g.val.finrank_map_eq _

theorem total (g : Derived O) (h : Totally O U) : Totally O (push g U) := by
  have k := inside O g.property
  constructor
  · rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩
    exact (k.1 x y).trans (h.1 x m y n)
  rintro _ ⟨x,m,rfl⟩
  exact (k.2 x).trans (h.2 x m)

def Related (O : Model K V) (U L : Submodule K V) := ∃ g : Derived O, push g U = L

theorem Related.refl (O : Model K V) (U : Submodule K V) :
    Related O U U := ⟨1,push_one O U⟩

theorem Related.symm (e : Related O U L) : Related O L U := by
  obtain ⟨g,rfl⟩ := e
  exact ⟨_,push_inv g U⟩

theorem Related.trans (a : Related O U W) (b : Related O W L) : Related O U L := by
  obtain ⟨g,rfl⟩ := a
  obtain ⟨f,rfl⟩ := b
  exact ⟨f*g,push_mul _ _ _⟩

theorem sub (t : Totally O U) (l : W ≤ U) : Totally O W :=
  ⟨fun _ m _ n => t.1 _ (l m) _ (l n),fun _ m => t.2 _ (l m)⟩

theorem enlarge (t : Totally O U) (l : W ≤ U) (h : x ∈ U) (n : x ∉ W) :
    Extends O W x := ⟨n,t.singular h,fun _ i => t.1 _ h _ (l i)⟩

theorem inc [Finite V] (h : x ∉ W) :
    finrank K ↥(W ⊔ K ∙ x : Submodule K V) = finrank K W + 1 := by
  have a := dimension_lt (W := W) (U := W ⊔ K ∙ x) le_sup_left
    (Submodule.mem_sup_right (mem_span_singleton_self x)) h
  exact le_antisymm (grow _ _) a

theorem choose [Finite V] {i : ℕ} (d : i ≤ finrank K U) :
    ∃ W : Submodule K V, W ≤ U ∧ finrank K W = i := by
  induction i with
  | zero => exact ⟨⊥,bot_le,finrank_bot _ _⟩
  | succ i ih =>
    obtain ⟨W,l,r⟩ := ih (by omega)
    obtain ⟨x,m,n⟩ := larger l (by omega)
    exact ⟨W ⊔ K ∙ x,sup_le l ((span_singleton_le_iff_mem _ _).mpr m),
      (inc n).trans (congrArg (·+1) r)⟩

theorem successor [Finite V] (l : W ≤ U) (h : x ∈ U) (n : x ∉ W)
    (d : finrank K U = finrank K W + 1) : U = W ⊔ K ∙ x := by
  letI : FiniteDimensional K U := Module.Finite.of_finite
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le l ((span_singleton_le_iff_mem _ _).mpr h))
    ((inc n).trans d.symm)).symm

theorem carry (h : Swing O W x y) (l : W ≤ U) (m : x ∈ U) :
    ∃ g : Derived O, (W ⊔ K ∙ y : Submodule K V) ≤ push g U := by
  obtain ⟨g,f,c,n,e⟩ := h
  refine ⟨g,sup_le (fun w a => ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)⟩
  · exact ⟨w,l a,f _ a⟩
  have v := pushed g m
  rw [e] at v
  simpa only [inv_smul_smul₀ n] using (push g U).smul_mem c⁻¹ v

end QIso.Supplement.Faces
