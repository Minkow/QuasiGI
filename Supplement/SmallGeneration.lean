import Supplement.IsometryPivot

/-!
# Generation by displacements on lines and singular short roots

Each correction enlarges the fixed space. A correction can be a
product of two rank-one elements. The generators used for the
order estimate still have displacement dimension at most two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar Recognition PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y : V} {g : fullGroup O}

theorem line_mem (g : fullGroup O) (l : Line g.val) : g ∈ Subgroup.closure (basic O) :=
  Subgroup.subset_closure (Or.inl l)

theorem reduce_two [Finite V] (a : alternating g) (n : g ≠ 1) :
    ∃ r ∈ Subgroup.closure (basic O), (∀ z, g.val z = z → r.val z = z) ∧
      ∃ x, g.val x ≠ x ∧ r.val x = g.val x := by
  obtain ⟨x,y,nx,ny,t⟩ := displacement_pair n
  have s := a.singular x
  have u := a.singular y
  by_cases b : O.B (delta g.val x) (delta g.val y) = 0
  · obtain ⟨r,h⟩ := Recognition.root s u b
    refine ⟨r,Subgroup.subset_closure (Or.inr ⟨_,_,nx,s,u,b,h⟩),?_,y,ny,?_⟩
    · intro z e
      rw [h,step_zero O _ _ (fixed g.property x _ e) (fixed g.property y _ e),add_zero]
    rw [h,Recognition.step,t,one_smul,a y,mul_zero,zero_smul,add_zero,delta_apply,add_sub_cancel]
  obtain ⟨c,nc,j⟩ := a.shiftable t b
  obtain ⟨f,i,k⟩ := j.realize s
  have p : O.B (g.val y) (f y) ≠ O.B (f y) (f y) := by
    have e := a y
    rw [delta_apply,O.B.sub_left,sub_eq_zero] at e
    rw [i.1,k,O.B.add,O.B.scale,t,a.cross t,e,mul_one,mul_one]
    exact fun w => nc (add_left_cancel (w.trans (add_zero _).symm))
  obtain ⟨l,v,h,d,w⟩ := move O ((g.property.1 y y).trans (i.1 y y).symm)
    ((g.property.2 y).trans (i.2 y).symm) p
  let r : fullGroup O := ⟨l,v⟩
  let m : fullGroup O := ⟨f,i⟩
  have o : Line m.val := by
    refine ⟨delta g.val x,fun z => ?_⟩
    change f z - z ∈ _
    rw [k,add_sub_cancel_left]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  refine ⟨r*m,(Subgroup.closure _).mul_mem (line_mem r ⟨_,w⟩) (line_mem m o),
    fun z e => ?_,y,ny,h⟩
  have q : f z = z := by rw [k,fixed g.property _ _ e,mul_zero,zero_smul,add_zero]
  change l (f z) = z
  rw [q]
  exact d z (by
    have l := g.property.1 y z
    have j := i.1 y z
    rw [e] at l
    rw [q] at j
    exact l.trans j.symm)

theorem reduce [Finite V] (n : g ≠ 1) :
    ∃ r ∈ Subgroup.closure (basic O), (∀ z, g.val z = z → r.val z = z) ∧
      ∃ x, g.val x ≠ x ∧ r.val x = g.val x := by
  by_cases a : alternating g
  · exact reduce_two a n
  obtain ⟨x,e⟩ := not_forall.mp a
  rw [delta_apply,O.B.sub_left,sub_eq_zero] at e
  obtain ⟨r,hr,hit,fix,s⟩ := move O (g.property.1 x x) (g.property.2 x) e
  refine ⟨⟨r,hr⟩,line_mem _ ⟨_,s⟩,fun z t => fix z ?_,x,fun eq => e (by rw [eq]),hit⟩
  have u := fixed g.property x z t
  rwa [delta_apply,O.B.sub_left,sub_eq_zero] at u

theorem increase [Finite V] (g : fullGroup O) (n : g ≠ 1) :
    ∃ r ∈ Subgroup.closure (basic O), LinearMap.ker (delta g.val) < LinearMap.ker (delta (r⁻¹ * g).val) := by
  obtain ⟨r,t,h,x,nx,e⟩ := reduce n
  refine ⟨r,t,lt_of_le_not_ge ?_ ?_⟩
  · intro y hy
    have k := (mem_fixed g y).mp hy
    rw [mem_fixed,inverse_fixes,k]
    exact (h y k).symm
  intro le
  apply nx
  apply (mem_fixed g x).mp
  apply le
  rw [mem_fixed,inverse_fixes]
  exact e.symm

theorem basic_generates [Finite V] (O : Model K V) : Subgroup.closure (basic O) = ⊤ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let dim (g : fullGroup O) := finrank K (LinearMap.ker (delta g.val))
  have le (g : fullGroup O) : dim g ≤ finrank K V := Submodule.finrank_le _
  apply top_unique
  intro g hg
  clear hg
  generalize h : finrank K V - dim g = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases t : g = 1
    · rw [t]
      exact Subgroup.one_mem _
    obtain ⟨r,hr,m⟩ := increase g t
    have lt : dim g < dim (r⁻¹*g) := Submodule.finrank_lt_finrank_of_lt m
    have a := ih (finrank K V - dim (r⁻¹*g)) (by have := le (r⁻¹*g); omega) (g := r⁻¹*g) rfl
    have b := (Subgroup.closure (basic O)).mul_mem hr a
    rwa [mul_inv_cancel_left] at b

theorem generates [Finite V] (O : Model K V) : Subgroup.closure (smallSet O) = ⊤ := by
  refine top_unique ((basic_generates O).ge.trans (Subgroup.closure_mono ?_))
  rintro g (⟨x,s⟩|⟨x,y,_,_,_,_,a⟩)
  · exact ⟨x,0,fun z => Submodule.mem_sup_left (s z)⟩
  refine ⟨y,x,fun z => ?_⟩
  rw [delta_apply,a,add_sub_cancel_left]
  exact in_plane _ _ _ _

end QIso.Supplement.Isometry
